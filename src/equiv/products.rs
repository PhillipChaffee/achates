//! Lean product types as the port's results spell them: `A × B × C`,
//! split into its parts.

/// `A × B` as `A` and `B`: split at the first `×` outside parentheses.
pub(super) fn pair_type(t: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (i, c) in t.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            '×' if depth == 0 => {
                return Some((t.get(..i)?.trim(), t.get(i + '×'.len_utf8()..)?.trim()));
            }
            _ => {}
        }
    }
    None
}

/// `(t)` as `t`.
pub(crate) fn unparen(t: &str) -> &str {
    t.strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(t)
}

/// The parts of `t` as a right-nested product: `A × B × C` gives `A`,
/// `B` and `C`; a part in parentheses stays whole.
pub(crate) fn components(t: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = t;
    while let Some((a, b)) = pair_type(rest) {
        out.push(unparen(a));
        rest = b;
    }
    out.push(unparen(rest));
    out
}
