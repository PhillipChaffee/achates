//! The template for a C string argument that may be NULL, where the port
//! takes an `Option` of the bytes before the NUL: `mp_url_escape`'s set of
//! characters to leave alone.

use super::Param;

/// Whether a C parameter that Achates gives the Lean type `c_lean` and
/// whose C type is `ir` is such a string against the port's `rust`.
pub(super) fn is(c_lean: &str, ir: &str, rust: &str) -> bool {
    c_lean == "Ptr" && super::is_char_ptr(ir) && rust == "Option (Slice Std.U8)"
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    (
        format!(
            "({n} : Achates.Ptr) (s_{n} : Option (Aeneas.Std.Slice Aeneas.Std.U8)) (h_{n} : Equiv.OptCStr m {n} (s_{n}.map (·.val)))"
        ),
        format!("s_{n}"),
        "optional C string",
        Some(format!(
            "`{n}` (`{ir}`) is NULL where `s_{n}` is `none`, and points to live memory holding the bytes of the slice and then a NUL where it is `some`"
        )),
    )
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::super::{Proto, Statement, StructArgs, statement};
    use crate::equiv::lean::Def;

    fn def(name: &str, params: &[(&str, &str)], ret: &str) -> Def {
        Def {
            name: name.to_owned(),
            params: params
                .iter()
                .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
                .collect(),
            ret: ret.to_owned(),
            body: String::new(),
            axiom: false,
            text: String::new(),
        }
    }

    /// `int count(ptr ok)` for the C type `ir`, against a port that takes
    /// an optional slice.
    fn state(ir: &str) -> Result<Statement, String> {
        statement(
            "t",
            &def("C.count", &[("fuel", "Nat"), ("ok", "Ptr")], "M I32"),
            &Proto {
                params: vec![ir.to_owned()],
                ret: "int:i32".to_owned(),
            },
            &def(
                "R.count",
                &[("ok", "Option (Slice Std.U8)")],
                "Result Std.I32",
            ),
            None,
            false,
            &StructArgs::new(),
        )
    }

    #[test]
    fn a_c_string_that_may_be_null_is_the_ports_option() {
        let st = state("ptr<const char:i8>").unwrap();
        assert!(
            st.text.contains(
                "(ok : Achates.Ptr) (s_ok : Option (Aeneas.Std.Slice Aeneas.Std.U8)) \
                 (h_ok : Equiv.OptCStr m ok (s_ok.map (·.val)))"
            ),
            "{}",
            st.text
        );
        assert!(st.text.contains("(R.count s_ok)"), "{}", st.text);
        assert_eq!(st.shape, "optional C string arguments, scalar result");
    }

    #[test]
    fn a_pointer_to_numbers_is_no_optional_string() {
        assert!(state("ptr<const int:i32>").is_err());
    }
}
