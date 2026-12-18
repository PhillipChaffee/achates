//! C string arguments a function hands to the outside world, with a local
//! of its own (`mp_path_exists`: `struct stat st; stat (path, &st)`). The
//! struct tier has the steps of a local handed to the world
//! (`Equiv/Locals.lean`) and of the world's calls (`host_call`), so such a
//! theorem starts there. Its module (`Equiv/CStrWorld.lean`) adds what a C
//! string argument needs: the tier's first `simp` takes each `IsCStr`
//! hypothesis apart with `Equiv.isCStr_world`, which gives the port's
//! `cstr` of the bytes as their content, so the port's `cstr` stays folded
//! for that fact to rewrite.

use crate::equiv::shape::Statement;

/// The module of the steps, and its file.
pub(super) const MODULE: (&str, &str) = ("Equiv.CStrWorld", "Equiv/CStrWorld.lean");

/// The lemma that takes a C string argument apart, which the struct
/// tier's first `simp` uses.
const LEMMA: &str = "Equiv.isCStr_world";

/// The port's `cstr`, which the lemma names.
const CSTR: &str = "rmpv_misc.clib.cstr";

/// Whether `st` takes C strings and the outside world, and no `bstr`, no
/// struct and no talloc parent, whose own templates and tiers take them.
pub(super) fn applies(st: &Statement) -> bool {
    st.cstr_arg && st.world() && !st.bstr_arg && !st.struct_tier() && !st.alloc()
}

/// The theorem's unfold list `unfold` with the lemma, and without the
/// port's `cstr`.
pub(super) fn adjust(unfold: &mut Vec<String>) {
    unfold.retain(|n| n != CSTR);
    unfold.push(LEMMA.to_owned());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::equiv::shape::Passed;

    fn statement(shape: &str) -> Statement {
        Statement {
            shape: shape.to_owned(),
            text: String::new(),
            preconditions: Vec::new(),
            bstr_arg: false,
            cstr_arg: true,
            byte_arg: false,
            relations: Vec::new(),
            result_struct: None,
            passed: vec![("path".to_owned(), Passed::CStr)],
            back: Vec::new(),
        }
    }

    #[test]
    fn only_c_strings_handed_to_the_world_take_the_steps() {
        let world = "C string arguments and the outside world, scalar result";
        assert!(applies(&statement(world)));
        assert!(!applies(&statement("C string arguments, scalar result")));
        let mut bstr = statement(world);
        bstr.bstr_arg = true;
        assert!(!applies(&bstr));
        let mut parent = statement(world);
        parent
            .passed
            .push(("talloc_ctx".to_owned(), Passed::Parent));
        assert!(!applies(&parent));
        let mut strukt = statement(world);
        strukt.passed.push(("s".to_owned(), Passed::Struct));
        assert!(!applies(&strukt));
    }

    #[test]
    fn the_port_s_cstr_stays_folded_for_the_lemma() {
        let mut unfold = vec![
            "rmpv_misc.bstr.bstr0".to_owned(),
            "rmpv_misc.clib.cstr".to_owned(),
            "rmpv_misc.clib.strlen".to_owned(),
        ];
        adjust(&mut unfold);
        assert_eq!(
            unfold,
            [
                "rmpv_misc.bstr.bstr0",
                "rmpv_misc.clib.strlen",
                "Equiv.isCStr_world"
            ]
        );
    }
}
