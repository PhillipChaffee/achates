//! A member that is an array of integers (`uint64_t v[4]` of
//! `mp_rand_state`), where the port's field is an array of as many of the
//! same integer (`[u64; 4]`): one fact for each element, at its own byte
//! (`Equiv.elt`, `Equiv/ArrayMember.lean`). An array of bytes stays out of
//! its struct's relation (`stream_aes_ctr.c`'s `iv`): its bytes are a
//! region, as a buffer's are, and not so many members.

use super::structs::int_type;

/// The element of a Rust array the facts name.
const ELT: &str = "Equiv.elt ";

/// The module that defines it, with the steps of the struct tier for an
/// array's elements, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.ArrayMember", "Equiv/ArrayMember.lean");

/// Whether the text of a relation names an array's elements.
pub(crate) fn named(text: &str) -> bool {
    text.contains(ELT)
}

/// The most elements an array member may have here: its facts are one
/// conjunct for each.
const MOST: u64 = 16;

/// The facts of the member at byte `o` of C type `ty` (`array<unsigned
/// long:u64; 4>`), where the port's value `v` is of type `rty`
/// (`Array Std.U64 4#usize`), if the two are arrays of as many of the same
/// integer, wider than a byte.
pub(super) fn fact(ty: &str, o: u64, v: &str, rty: &str) -> Option<String> {
    let (elem, n) = ty
        .strip_prefix("array<")?
        .strip_suffix('>')?
        .rsplit_once("; ")?;
    let n: u64 = n.parse().ok().filter(|n| (1..=MOST).contains(n))?;
    let lean = int_type(elem)?;
    if rty != format!("Array Std.{lean} {n}#usize") {
        return None;
    }
    let size = lean.trim_start_matches(['I', 'U']).parse::<u64>().ok()? / 8;
    if size == 1 {
        return None;
    }
    let facts: Vec<String> = (0..n)
        .map(|k| {
            format!(
                "Equiv.FieldIs m p {} Achates.{lean} ⟨({ELT}{v} {k}).bv⟩",
                o + size * k
            )
        })
        .collect();
    Some(facts.join(" ∧\n  "))
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    #[test]
    fn one_fact_for_each_element() {
        let f = fact(
            "array<unsigned long:u64; 4>",
            8,
            "v.words",
            "Array Std.U64 4#usize",
        )
        .unwrap();
        assert_eq!(f.lines().count(), 4);
        assert!(f.starts_with("Equiv.FieldIs m p 8 Achates.U64 ⟨(Equiv.elt v.words 0).bv⟩ ∧\n"));
        assert!(f.ends_with("Equiv.FieldIs m p 32 Achates.U64 ⟨(Equiv.elt v.words 3).bv⟩"));
        assert!(named(&f));
    }

    #[test]
    fn arrays_of_another_length_or_integer_do_not_relate() {
        let c = "array<unsigned long:u64; 4>";
        assert_eq!(fact(c, 0, "v", "Array Std.U64 3#usize"), None);
        assert_eq!(fact(c, 0, "v", "Array Std.I64 4#usize"), None);
        assert_eq!(fact(c, 0, "v", "Slice Std.U64"), None);
        assert_eq!(fact("unsigned long:u64", 0, "v", "Std.U64"), None);
        assert_eq!(
            fact(
                "array<unsigned char:u8; 4096>",
                0,
                "v",
                "Array Std.U8 4096#usize"
            ),
            None
        );
    }
}
