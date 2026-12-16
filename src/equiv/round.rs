//! `mp_round_next_power_of_2` (`common/common.c`), which `stream/` calls
//! with its emitted definition (`stream_resize_buffer` rounds the ring's
//! length with it). Unfolded, its checks split each theorem that reaches
//! it on both sides, and the size it rounds to is `1 << l` for an `l` that
//! `omega` cannot bound. `Equiv/Round.lean` gives both sides' calls one
//! value (`Equiv.Round.round`, the least power of 2 at or above the
//! argument) and the bounds `omega` needs; a theorem that unfolds both
//! definitions unfolds those equations in their place.

/// The module of the equations, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Round", "Equiv/Round.lean");

/// The callee's emitted C definition.
const C: &str = "Misc.Common.Common_c.mp_round_next_power_of_2";

/// The port's function, as the stream port's translation names its copy.
const RUST: &str = "rmpv_stream.rmpv_misc.common.mp_round_next_power_of_2";

/// The equations, in place of the two definitions, and the value on 0
/// as each side gives it.
const EQUATIONS: [&str; 4] = [
    "Equiv.Round.mp_round_next_power_of_2_c",
    "Equiv.Round.mp_round_next_power_of_2_port",
    "Equiv.Round.round_zero",
    "Equiv.Round.round_bv_zero",
];

/// Replaces the two definitions in `unfold` by the equations, where it
/// has both; whether it did.
pub(crate) fn replace(unfold: &mut Vec<String>) -> bool {
    if !(unfold.iter().any(|n| n == C) && unfold.iter().any(|n| n == RUST)) {
        return false;
    }
    unfold.retain(|n| n != C && n != RUST);
    unfold.extend(EQUATIONS.iter().map(|e| (*e).to_owned()));
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_definitions_give_way_to_the_equations() {
        let mut unfold: Vec<String> = ["A.f", C, "Misc.Common.Common_c.mp_log2", RUST]
            .iter()
            .map(|s| (*s).to_owned())
            .collect();
        assert!(replace(&mut unfold));
        assert_eq!(
            unfold,
            [
                "A.f",
                "Misc.Common.Common_c.mp_log2",
                EQUATIONS[0],
                EQUATIONS[1],
                EQUATIONS[2],
                EQUATIONS[3]
            ]
        );
    }

    #[test]
    fn one_side_alone_is_left_as_it_is() {
        let mut unfold = vec![C.to_owned(), "A.f".to_owned()];
        assert!(!replace(&mut unfold));
        assert_eq!(unfold, [C, "A.f"]);
    }
}
