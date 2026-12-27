//! The operations of a C side in order, by which a template takes it.

use crate::equiv::loops;

/// The operations of the C side's `body` in order, a word for each: the
/// name of an operation of the runtime, `call` for a call of an emitted
/// function, `let` and `set` for a variable made and set, `if` with the
/// comparison it makes, and the loops and jumps by their own names. An
/// `if` that only leaves the loop is `break-if`.
pub(in crate::equiv::sides) fn ops(body: &str) -> Vec<String> {
    body.lines().map(str::trim).filter_map(op).collect()
}

/// The comparisons of a condition, the longer spellings first.
const COMPARISONS: [&str; 6] = ["==", "!=", "≤", "≥", "<", ">"];

/// `word` with the comparison the condition or value `e` makes, if any.
fn compared(word: &str, e: &str) -> String {
    let found = COMPARISONS.iter().find(|c| e.contains(&format!(" {c} ")));
    format!("{word}{}", found.unwrap_or(&""))
}

/// The operation of one line of a body ([`ops`]); none for a line that
/// only closes a block, or that starts or ends a group of functions that
/// call each other, which the parser leaves in the body before it.
fn op(line: &str) -> Option<String> {
    if matches!(line, "" | "mutual" | "end") || line.starts_with(": M ") {
        return None;
    }
    if line == loops::FUEL_LOOP {
        return Some("loop".to_owned());
    }
    if line == "for _ in Once.mk do" {
        return Some("once".to_owned());
    }
    if let Some(cond) = line.strip_prefix("if ") {
        let word = if cond.ends_with(" then break") {
            "break-if"
        } else {
            "if"
        };
        return Some(compared(word, cond));
    }
    if let Some((_, value)) = line.split_once(" ← ") {
        return Some(value_op(value));
    }
    if line.starts_with("let ") {
        return Some("let".to_owned());
    }
    if let Some((_, value)) = line.split_once(" := ") {
        return Some(compared("set", value));
    }
    Some(value_op(line))
}

/// The operation at the head of `e`.
fn value_op(e: &str) -> String {
    if e.split_whitespace()
        .any(|w| w.trim_end_matches(')') == "fuel")
    {
        return "call".to_owned();
    }
    let head = e.split_whitespace().next().unwrap_or(e);
    head.trim_start_matches('(').to_owned()
}
