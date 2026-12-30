#![expect(
    clippy::expect_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;

use super::*;
use crate::equiv::lean;

const C: &str = include_str!("../testdata/printf_c.lean");
const RUST: &str = include_str!("../testdata/printf_rust.lean");

const VA: (&str, &str) = (
    "Misc.Misc.Bstr_c.bstr_xappend_vasprintf",
    "rmpv_misc.bstr.bstr_xappend_vasprintf",
);
const VARIADIC: (&str, &str) = (
    "Misc.Misc.Bstr_c.bstr_xappend_asprintf",
    "rmpv_misc.bstr.bstr_xappend_asprintf",
);

fn defs(text: &str) -> BTreeMap<String, Def> {
    lean::parse(text)
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect()
}

fn passed(last: (&str, Passed)) -> Vec<(String, Passed)> {
    [
        ("talloc_ctx", Passed::Parent),
        ("s", Passed::TaBstr),
        ("fmt", Passed::CStr),
        last,
    ]
    .iter()
    .map(|(n, k)| ((*n).to_owned(), *k))
    .collect()
}

/// The contract of `vsnprintf` with its clause, as the linker gives it.
fn linked() -> Linked {
    Linked {
        binders: vec![
            "[Misc.Ext.vsnprintf]".to_owned(),
            "(contract_vsnprintf : Equiv.Contract.vsnprintf ..)".to_owned(),
            "(contract_vsnprintf_va : Equiv.Contract.vaKept Misc.Ext.vsnprintf.call)".to_owned(),
        ],
        libc: vec![(
            "contract_vsnprintf".to_owned(),
            "Equiv.Contract.vsnprintf".to_owned(),
        )],
        ..Linked::default()
    }
}

fn script_of(
    c_text: &str,
    (c, rust): (&str, &str),
    last: (&str, Passed),
    linked: &Linked,
) -> Result<String, String> {
    let (c_defs, r_defs) = (defs(c_text), defs(RUST));
    let c = c_defs.get(c).ok_or("no C definition")?;
    script(c, rust, &passed(last), linked, (&c_defs, &r_defs))
}

#[test]
fn the_va_list_function_is_the_template_at_its_strings() {
    let s = script_of(C, VA, ("ap", Passed::VaList), &linked()).expect("a script");
    assert!(
        s.starts_with(&format!(
            "exact Equiv.Printf.vasprintf_equal {} rmpv_misc.cprintf.PrintfError.Failed\n  \
             (a1 := Misc.Statics.str_21) (a2 := Misc.Statics.str_22) \
             (a3 := Misc.Statics.str_23) (a4 := Misc.Statics.str_24) \
             (rr := rmpv_misc.bstr.resize_append)\n  \
             (c := fun fuel => Misc.Misc.Bstr_c.bstr_xappend_vasprintf fuel) \
             (p := rmpv_misc.bstr.bstr_xappend_vasprintf)\n  \
             contract_vsnprintf contract_vsnprintf_va (fun _ => rfl)\n",
            ctors("rmpv_misc")
        )),
        "{s}"
    );
    assert!(s.contains("unfold rmpv_misc.bstr.bstr_xappend_vasprintf Equiv.Printf.vasprintfR"));
    assert!(s.ends_with(
        "h_talloc_ctx h_s h_fmt h_ap h_ap_args h_s_fmt h_s_ap h_s_fits h_s_short h_s_room \
         h_ap_modelled"
    ));
}

#[test]
fn the_variadic_wrapper_is_the_template_around_the_va_list_function() {
    let s = script_of(C, VARIADIC, ("args", Passed::VaArgs), &linked()).expect("a script");
    assert!(s.starts_with("exact Equiv.Printf.asprintf_equal "), "{s}");
    assert!(s.contains("(c := fun fuel => Misc.Misc.Bstr_c.bstr_xappend_asprintf fuel)"));
    assert!(s.contains(
        "unfold rmpv_misc.bstr.bstr_xappend_asprintf rmpv_misc.bstr.bstr_xappend_vasprintf \
         Equiv.Printf.vasprintfR"
    ));
    assert!(s.ends_with(
        "h_talloc_ctx h_s h_fmt h_args h_s_fmt h_s_args h_s_fits h_s_short h_s_room \
         h_args_modelled"
    ));
}

#[test]
fn another_body_or_contract_is_not_the_template() {
    // A body that formats through the list it was handed, not a copy.
    let copied = "    VaList.copy copy_2 ap_v «va call»\n";
    assert!(C.contains(copied));
    let uncopied = C.replace(copied, "");
    assert!(script_of(&uncopied, VA, ("ap", Passed::VaList), &linked()).is_err());
    // The wrapper reaches it too.
    assert!(script_of(&uncopied, VARIADIC, ("args", Passed::VaArgs), &linked()).is_err());
    // An assertion with other strings.
    let fewer = C.replace("Statics.str_23", "Statics.str_22");
    assert!(script_of(&fewer, VA, ("ap", Passed::VaList), &linked()).is_err());
    // No clause on the `va_list`s.
    let mut bare = linked();
    bare.binders.pop();
    assert!(script_of(C, VA, ("ap", Passed::VaList), &bare).is_err());
    // Arguments in another place.
    let (c_defs, r_defs) = (defs(C), defs(RUST));
    let c = c_defs.get(VA.0).expect("the C definition");
    let mut swapped = passed(("ap", Passed::VaList));
    swapped.swap(2, 3);
    assert!(script(c, VA.1, &swapped, &linked(), (&c_defs, &r_defs)).is_err());
    assert!(takes(&swapped));
    assert!(!takes(&swapped[..2]));
}
