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
    let names = ["a", "b", "c"];
    let mut c_params = vec![("fuel", "Nat")];
    let (mut irs, mut r_params) = (Vec::new(), Vec::new());
    for (n, ((lean, ir), rust)) in names.iter().zip(given) {
        c_params.push((n, lean));
        irs.push((*ir).to_owned());
        r_params.extend(rust.iter().map(|r| (*n, *r)));
    }
    let ((lean, ir), rust) = ret;
    let parts: Vec<String> = rust
        .iter()
        .chain(backs)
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

#[test]
fn every_type_against_every_type() {
    let mut arguments = String::new();
    for c in C_TYPES {
        for ((_, rust), back, st) in taken(*c) {
            let head = format!("{} ↔ {} back {back:?}", c.1, rust.join(", "));
            match st {
                Ok(st) => writeln!(arguments, "{head}: {}", says(&st)),
                Err(why) if told(&why) => writeln!(arguments, "{head}: not: {why}\n"),
                Err(_) => Ok(()),
            }
            .unwrap();
        }
    }
    let mut results = String::new();
    for c in C_TYPES {
        for rust in RUST_TYPES {
            let bytes = (("Agg", "struct bstr"), vec!["Slice Std.U8"]);
            for given in [vec![], vec![bytes]] {
                let head = format!("{} ↔ {rust} of {} arguments", c.1, given.len());
                match stated(&given, (*c, vec![*rust]), &[]) {
                    Ok(st) => writeln!(results, "{head}: {}", says(&st)),
                    Err(why) if told(&why) => writeln!(results, "{head}: not: {why}\n"),
                    Err(_) => Ok(()),
                }
                .unwrap();
            }
        }
    }
    let now = [
        ("arguments.txt".into(), arguments),
        ("results.txt".into(), results),
    ];
    compare("equiv-types", now.into());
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
    let mut out = String::new();
    for (a, a_back) in &ways {
        for (b, b_back) in &ways {
            let backs: Vec<&str> = a_back.iter().chain(b_back).copied().collect();
            let text = |g: &Given<'_>, back: &Option<&str>| {
                let back = if back.is_some() { " back" } else { "" };
                format!("{} ↔ {}{back}", g.0.1, g.1.join(", "))
            };
            let head = format!("{}; {}", text(a, a_back), text(b, b_back));
            match stated(&[a.clone(), b.clone()], int.clone(), &backs) {
                Ok(st) => {
                    let all = says(&st);
                    let both = all.lines().filter(|l| {
                        let names =
                            |n: &str| l.split(|c: char| !c.is_alphanumeric()).any(|w| w == n);
                        names("a") && names("b") || l.contains("Equiv.Equal")
                    });
                    writeln!(out, "{head}").unwrap();
                    for l in both {
                        writeln!(out, "  {}", l.trim()).unwrap();
                    }
                }
                Err(why) => {
                    writeln!(out, "{head}\n  not: {why}").unwrap();
                }
            }
        }
    }
    compare("equiv-pairs", [("pairs.txt".into(), out)].into());
}
