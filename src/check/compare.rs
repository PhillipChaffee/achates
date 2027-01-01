//! When a line the Lean driver printed and a line the C harness printed
//! count as the same result.
//!
//! For a function that takes `Adjacency` the driver runs each input with
//! both answers and prints each different result once, separated by
//! [`EITHER`]. The C agrees when it agrees with one of them: the layout it
//! ran on gave one of the two answers. In the same way a function compiled
//! with `-fno-signed-zeros` is run with every `-0.0` of the input as it is
//! and as `0.0`.

use std::num::FpCategory;

/// How the Lean definition ended on one input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Class {
    Ok,
    /// Undefined behaviour: the C standard says nothing, so C is not run.
    Undefined,
    /// A failed `assert` or a call of `abort`: C must die from `abort` too.
    Aborts,
    /// Defined C the model does not cover: nothing to compare.
    Unsupported,
    OutOfFuel,
    /// The driver itself failed, or printed something else.
    Broken,
}

/// Separates the results of one input under different answers of
/// `Adjacency` (`AchatesCheck.eitherSep`).
pub(crate) const EITHER: &str = " ‖ ";

/// The results of one input, one per answer of `Adjacency` that gave a
/// different one; a single result for a function that does not take it.
pub(crate) fn answers(lean: &str) -> std::str::Split<'_, &'static str> {
    lean.split(EITHER)
}

/// Whether the result of an input depended on `Adjacency`'s answer, or on
/// the sign of a zero that the compiler may ignore.
pub(crate) fn depends_on_a_choice(lean: &str) -> bool {
    lean.contains(EITHER)
}

/// How the Lean definition ended on one input, over all answers: a failure
/// of the check first, then a result C can be compared with, then the
/// reasons not to run C.
pub(crate) fn class(lean: &str) -> Class {
    let classes: Vec<Class> = answers(lean).map(class_one).collect();
    [
        Class::Broken,
        Class::OutOfFuel,
        Class::Ok,
        Class::Aborts,
        Class::Undefined,
        Class::Unsupported,
    ]
    .into_iter()
    .find(|c| classes.contains(c))
    .unwrap_or(Class::Broken)
}

fn class_one(lean: &str) -> Class {
    let head = lean.split(' ').next().unwrap_or("");
    match head {
        "ok" => Class::Ok,
        "ub" => Class::Undefined,
        "assert" | "abort" => Class::Aborts,
        "unsupported" => Class::Unsupported,
        "fuel" => Class::OutOfFuel,
        _ => Class::Broken,
    }
}

const fn is_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '?' | ':' | '+' | '_' | '-')
}

/// Splits a result into words and single separator characters.
fn words(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = None;
    for (i, c) in s.char_indices() {
        if is_word(c) {
            start.get_or_insert(i);
        } else {
            if let Some(b) = start.take() {
                out.push(s.get(b..i).unwrap_or(""));
            }
            out.push(s.get(i..i + c.len_utf8()).unwrap_or(""));
        }
    }
    if let Some(b) = start {
        out.push(s.get(b..).unwrap_or(""));
    }
    out
}

/// The float the drivers printed as `D<bits>` or `S<bits>`, and that letter.
fn float(w: &str) -> Option<(char, f64)> {
    let bits = w.get(1..)?;
    Some(match w.chars().next()? {
        'D' => ('D', f64::from_bits(bits.parse().ok()?)),
        'S' => ('S', f32::from_bits(bits.parse().ok()?).into()),
        _ => return None,
    })
}

/// Bit patterns must be equal, with two exceptions: any NaN equals any NaN
/// (C does not fix the payload or the sign of a NaN result), and a zero
/// equals a zero of the other sign (the build passes `-fno-signed-zeros`,
/// which lets the compiler pick either).
fn floats_agree(a: (char, f64), b: (char, f64)) -> bool {
    let both = |kind: FpCategory| a.1.classify() == kind && b.1.classify() == kind;
    let same = a.1.to_bits() == b.1.to_bits();
    a.0 == b.0 && (same || both(FpCategory::Nan) || both(FpCategory::Zero))
}

/// Hexadecimal bytes agree when they are equal, where `??` in the Lean
/// text (a byte the model holds as indeterminate) agrees with any byte.
fn hex_agree(lean: &str, c: &str) -> bool {
    lean.contains("??")
        && lean.len() == c.len()
        && lean.len().is_multiple_of(2)
        && lean
            .as_bytes()
            .chunks(2)
            .zip(c.as_bytes().chunks(2))
            .all(|(l, r)| l == b"??" || l == r)
}

fn word_agrees(lean: &str, c: &str) -> bool {
    if lean == c {
        return true;
    }
    match (float(lean), float(c)) {
        (Some(a), Some(b)) => floats_agree(a, b),
        _ => hex_agree(lean, c),
    }
}

/// Whether a C result is the harness's report of a call that ran past its
/// time limit.
pub(crate) fn is_timeout(c: &str) -> bool {
    c.starts_with("timeout")
}

/// Whether the C harness's line reports what the Lean driver's line does,
/// under one of the answers of `Adjacency`.
pub(crate) fn agree(lean: &str, c: &str) -> bool {
    answers(lean).any(|l| agree_one(l, c))
}

fn agree_one(lean: &str, c: &str) -> bool {
    match class_one(lean) {
        Class::Aborts => c == "aborted",
        Class::Ok => {
            let (l, r) = (words(lean), words(c));
            l.len() == r.len() && l.iter().zip(&r).all(|(a, b)| word_agrees(a, b))
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_lines_agree_and_different_ones_do_not() {
        assert!(agree("ok ret=5 in0=6162", "ok ret=5 in0=6162"));
        assert!(!agree("ok ret=5 in0=6162", "ok ret=6 in0=6162"));
        assert!(!agree("ok ret=5", "ok ret=5 in0=61"));
    }

    #[test]
    fn floats_compare_by_bits_except_nan_payload_and_zero_sign() {
        let (pz, nz) = (0f64.to_bits(), (-0f64).to_bits());
        let (nan1, nan2) = (f64::NAN.to_bits(), f64::NAN.to_bits() | 1 | (1 << 63));
        assert!(agree(&format!("ok ret=D{pz}"), &format!("ok ret=D{nz}")));
        assert!(agree(
            &format!("ok ret=D{nan1}"),
            &format!("ok ret=D{nan2}")
        ));
        let one = 1f64.to_bits();
        assert!(!agree(
            &format!("ok ret=D{one}"),
            &format!("ok ret=D{}", one + 1)
        ));
        assert!(!agree(
            &format!("ok ret=D{}", f64::INFINITY.to_bits()),
            &format!("ok ret=D{nan1}")
        ));
        let (spz, snz) = (0f32.to_bits(), (-0f32).to_bits());
        assert!(agree(&format!("ok ret=S{spz}"), &format!("ok ret=S{snz}")));
        assert!(!agree(&format!("ok ret=S{spz}"), &format!("ok ret=D{pz}")));
    }

    #[test]
    fn an_indeterminate_byte_agrees_with_any_byte_and_only_there() {
        assert!(agree("ok ret=bstr(new,2,61??)", "ok ret=bstr(new,2,61ff)"));
        assert!(!agree("ok ret=bstr(new,2,61??)", "ok ret=bstr(new,2,62ff)"));
        assert!(!agree("ok ret=bstr(new,2,61??)", "ok ret=bstr(new,2,61)"));
    }

    #[test]
    fn a_model_abort_agrees_only_with_a_c_abort() {
        assert_eq!(class("assert x > 0"), Class::Aborts);
        assert!(agree("assert x > 0", "aborted"));
        assert!(agree("abort", "aborted"));
        assert!(!agree("assert x > 0", "returned"));
        assert!(!agree("abort", "signal 11"));
    }

    #[test]
    fn c_agrees_with_either_answer_of_the_layout() {
        let both = "ok ret=0 ‖ ok ret=1";
        assert!(depends_on_a_choice(both));
        assert_eq!(class(both), Class::Ok);
        assert!(agree(both, "ok ret=0"));
        assert!(agree(both, "ok ret=1"));
        assert!(!agree(both, "ok ret=2"));
        let ub_or_ok = "ub x ‖ ok ret=1";
        assert_eq!(class(ub_or_ok), Class::Ok);
        assert!(agree(ub_or_ok, "ok ret=1"));
        assert_eq!(class("ub x ‖ unsupported y"), Class::Undefined);
        assert_eq!(class("ok ret=1 ‖ fuel"), Class::OutOfFuel);
        assert!(!depends_on_a_choice("ok ret=1"));
    }

    #[test]
    fn other_classes_never_agree() {
        assert_eq!(class("ub shift by 64"), Class::Undefined);
        assert_eq!(class("unsupported x"), Class::Unsupported);
        assert_eq!(class("fuel"), Class::OutOfFuel);
        assert_eq!(class("harness unsupported check harness: x"), Class::Broken);
        assert!(!agree("fuel", "fuel"));
    }

    #[test]
    fn what_stands_between_the_words_counts() {
        assert_eq!(words("ok ‖ a,é"), ["ok", " ", "‖", " ", "a", ",", "é"]);
        assert!(!agree("ok ret=5,in0=61", "ok ret=5 in0=61"));
    }
}
