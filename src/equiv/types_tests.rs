//! Every C type against every Rust type: which of them a statement relates,
//! as an argument, as a result and two arguments at a time, and in what
//! words. Kept in `tests/fixtures/golden/equiv-types`.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::tests::{def, structs};
use super::*;
use crate::golden_tests::compare;

/// C types: the Lean type and the type as clang writes it.
const C_TYPES: &[(&str, &str)] = &[
    ("U8", "unsigned char:u8"),
    ("I8", "char:i8"),
    ("U16", "unsigned short:u16"),
    ("I16", "short:i16"),
    ("U32", "unsigned int:u32"),
    ("I32", "int:i32"),
    ("U64", "unsigned long:u64"),
    ("I64", "long:i64"),
    ("Bool", "_Bool:u8"),
    ("F64", "double:f64"),
    ("Agg", "struct bstr"),
    ("Agg", "struct s"),
    ("Ptr", "ptr<char:i8>"),
    ("Ptr", "ptr<const char:i8>"),
    ("Ptr", "ptr<const unsigned char:u8>"),
    ("Ptr", "ptr<void>"),
    ("Ptr", "ptr<const void>"),
    ("Ptr", "ptr<int:i32>"),
    ("Ptr", "ptr<const int:i32>"),
    ("Ptr", "ptr<unsigned long:u64>"),
    ("Ptr", "ptr<struct bstr>"),
    ("Ptr", "ptr<const struct bstr>"),
    ("Ptr", "ptr<struct s>"),
    ("Ptr", "ptr<const struct s>"),
    ("Ptr", "ptr<struct t>"),
    ("Ptr", "ptr<struct tree>"),
    ("Ptr", "ptr<struct mp_log>"),
    ("Ptr", "ptr<struct __va_list_tag>"),
    ("Ptr", "ptr<ptr<char:i8>>"),
    ("Ptr", "ptr<ptr<const char:i8>>"),
    ("Ptr", "ptr<ptr<const unsigned char:u8>>"),
];

/// Rust types, as the Aeneas output writes them.
const RUST_TYPES: &[&str] = &[
    "Std.U8",
    "Std.I8",
    "Std.U16",
    "Std.I16",
    "Std.U32",
    "Std.I32",
    "Std.U64",
    "Std.I64",
    "Std.Usize",
    "Bool",
    "Slice Std.U8",
    "alloc.vec.Vec Std.U8",
    "Option (Slice Std.U8)",
    "Option (alloc.vec.Vec Std.U8)",
    "Option Std.Usize",
    "Slice (alloc.vec.Vec Std.U8)",
    "alloc.vec.Vec (alloc.vec.Vec Std.U8)",
    "Array Std.Usize 3#usize",
    "Slice cprintf.PrintfArg",
    "core.result.Result Std.I32 cprintf.PrintfError",
    "msg.MpLog",
    "m.S",
    "m.T",
    "m.Tree",
];

fn all_structs() -> StructArgs {
    let mut all = structs();
    let of_s = all
        .relations
        .get(&("s".to_owned(), "m.S".to_owned()))
        .cloned();
    let by_value = ("s by value".to_owned(), "m.S".to_owned());
    all.relations.extend(of_s.map(|r| (by_value, r)));
    let tree = TreeArg {
        rel: "Equiv.KGen.Tree".to_owned(),
        rust: "k.m.Tree".to_owned(),
    };
    all.trees.insert("m.Tree".to_owned(), tree);
    all
}

/// An argument of both sides: a C type and the Rust types the port takes
/// for it, a cursor's position after its bytes.
type Given<'a> = ((&'a str, &'a str), Vec<&'a str>);

/// The statement of a function of `given` that returns `ret` and gives
/// `backs` back.
fn stated(given: &[Given<'_>], ret: Given<'_>, backs: &[&str]) -> Result<Statement, String> {
    stated_in(None, given, ret, backs)
}

/// [`stated`], where the port takes the outside world and gives it back as
/// the part `world` of its result, if it is one.
fn stated_in(
    world: Option<usize>,
    given: &[Given<'_>],
    ret: Given<'_>,
    backs: &[&str],
) -> Result<Statement, String> {
    let names = ["a", "b", "c"];
    let mut c_params = vec![("fuel", "Nat")];
    let (mut irs, mut r_params) = (Vec::new(), Vec::new());
    if world.is_some() {
        r_params.extend([("inst", "host.Host H"), ("h", "H")]);
    }
    for (n, ((lean, ir), rust)) in names.iter().zip(given) {
        c_params.push((n, lean));
        irs.push((*ir).to_owned());
        r_params.extend(rust.iter().map(|r| (*n, *r)));
    }
    let ((lean, ir), rust) = ret;
    let mut types: Vec<&str> = rust.iter().chain(backs).copied().collect();
    if let Some(at) = world {
        types.insert(at, "H");
    }
    let parts: Vec<String> = types
        .iter()
        .map(|t| {
            if t.contains(' ') {
                format!("({t})")
            } else {
                (*t).to_owned()
            }
        })
        .collect();
    let r_ret = match parts.as_slice() {
        [] => "Result Unit".to_owned(),
        [one] => format!("Result {one}"),
        more => format!("Result ({})", more.join(" × ")),
    };
    let c = def("C.f", &c_params, &format!("M {lean}"));
    let r = def("k.m.f", &r_params, &r_ret);
    let proto = Proto {
        params: irs,
        ret: ir.to_owned(),
    };
    statement("t", &c, &proto, &r, None, false, &all_structs())
}

const VOID: Given<'_> = (("Unit", "void"), Vec::new());

/// The ways a port can take `c`, by every type it may have, and give it
/// back or not.
fn taken<'a>(
    c: (&'a str, &'a str),
) -> Vec<(Given<'a>, Option<&'a str>, Result<Statement, String>)> {
    let mut out = Vec::new();
    for rust in RUST_TYPES {
        for given in [vec![*rust], vec![*rust, "Std.Usize"]] {
            let back = *given.last().unwrap_or(rust);
            for back in [None, Some(back)] {
                let given = (c, given.clone());
                let st = stated(
                    std::slice::from_ref(&given),
                    VOID,
                    &back.into_iter().collect::<Vec<_>>(),
                );
                out.push((given, back, st));
            }
        }
    }
    out
}

/// What the statement says: its binders after the memory, a line each, and
/// the relation of the two outcomes.
fn says(st: &Statement) -> String {
    let (_, text) = st.text.split_once("(m : Achates.Mem)").unwrap_or_default();
    let (binders, rest) = text.split_once(" :\n").unwrap_or_default();
    let relation = rest.lines().next().unwrap_or_default().trim();
    let binders = binders.trim().replace(") (", ")\n  (");
    format!("{}\n  {binders}\n  {relation}\n", st.shape)
}

/// A refusal that says more than that the two types, or the numbers of the
/// parameters, are not alike.
fn told(why: &str) -> bool {
    why.contains(": ") && !why.starts_with("parameter lists differ")
}

/// Adds to `out` what came of the pair `head`, unless it is a plain refusal.
fn note(out: &mut String, head: &str, st: Result<Statement, String>) {
    match st {
        Ok(st) => writeln!(out, "{head}: {}", says(&st)).unwrap(),
        Err(why) if told(&why) => writeln!(out, "{head}: not: {why}\n").unwrap(),
        Err(_) => {}
    }
}

#[test]
fn every_type_as_an_argument() {
    let mut out = String::new();
    for ((c, rust), back, st) in C_TYPES.iter().flat_map(|c| taken(*c)) {
        let head = format!("{} ↔ {} back {back:?}", c.1, rust.join(", "));
        note(&mut out, &head, st);
    }
    compare("equiv-types/arguments", [("all.txt".into(), out)].into());
}

#[test]
fn every_type_as_a_result() {
    let mut out = String::new();
    let bytes = || (("Agg", "struct bstr"), vec!["Slice Std.U8"]);
    for c in C_TYPES {
        for rust in RUST_TYPES {
            for given in [vec![], vec![bytes()]] {
                let head = format!("{} ↔ {rust} of {} arguments", c.1, given.len());
                note(&mut out, &head, stated(&given, (*c, vec![*rust]), &[]));
            }
        }
    }
    compare("equiv-types/results", [("all.txt".into(), out)].into());
}

/// The lines of what `st` says that name both `a` and `b`, and the relation
/// of the two outcomes.
fn of_both(st: &Statement) -> String {
    let all = says(st);
    let both = all.lines().filter(|l| {
        let names = |n: &str| l.split(|c: char| !c.is_alphanumeric()).any(|w| w == n);
        names("a") && names("b") || l.contains("Equiv.Equal")
    });
    both.fold(String::new(), |out, l| out + "  " + l.trim() + "\n")
}

/// What a statement adds for two arguments that it says of neither alone:
/// that they lie apart, mostly.
#[test]
fn every_argument_beside_every_other() {
    let ways: Vec<(Given<'_>, Option<&str>)> = C_TYPES
        .iter()
        .flat_map(|c| taken(*c))
        .filter(|((c, _), _, st)| {
            let scalar = !c.1.starts_with("ptr<") && c.0 != "Agg";
            st.is_ok() && (!scalar || c.1 == "int:i32")
        })
        .map(|(given, back, _)| (given, back))
        .collect();
    let int: Given<'_> = (("I32", "int:i32"), vec!["Std.I32"]);
    let text = |(g, back): &(Given<'_>, Option<&str>)| {
        let back = back.map_or("", |_| " back");
        format!("{} ↔ {}{back}", g.0.1, g.1.join(", "))
    };
    let mut out = String::new();
    for a in &ways {
        for b in &ways {
            let backs: Vec<&str> = a.1.iter().chain(&b.1).copied().collect();
            let st = stated(&[a.0.clone(), b.0.clone()], int.clone(), &backs);
            let said = st.map_or_else(|why| format!("  not: {why}\n"), |st| of_both(&st));
            write!(out, "{}; {}\n{said}", text(a), text(b)).unwrap();
        }
    }
    compare("equiv-pairs", [("pairs.txt".into(), out)].into());
}

/// The world among the parts of the port's result: each other part is
/// where the world's place leaves it.
#[test]
fn every_argument_beside_the_world() {
    let int: Given<'_> = (("I32", "int:i32"), vec!["Std.I32"]);
    let mut out = String::new();
    for c in C_TYPES {
        for (given, back, st) in taken(*c) {
            if st.is_err() {
                continue;
            }
            let backs: Vec<&str> = back.into_iter().collect();
            for ret in [&VOID, &int] {
                for at in 0..=ret.1.len() + backs.len() {
                    let given_alone = std::slice::from_ref(&given);
                    let said = stated_in(Some(at), given_alone, ret.clone(), &backs);
                    let text = said.map_or_else(|why| format!("not: {why}\n"), |st| says(&st));
                    let (ir, rust) = (given.0.1, given.1.join(", "));
                    writeln!(
                        out,
                        "{ir} ↔ {rust} back {back:?}, {}, world {at}: {text}",
                        ret.0.1
                    )
                    .unwrap();
                }
            }
        }
    }
    compare("equiv-world", [("world.txt".into(), out)].into());
}
