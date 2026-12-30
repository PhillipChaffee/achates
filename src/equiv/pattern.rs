//! The text of a definition matched against a text with holes, for a
//! template that takes functions of one shape: the pattern is the emitted
//! text itself, with a `$name` for each name the function gives, so what
//! the template takes can be read off it.

use std::collections::BTreeMap;

/// What each hole of a pattern stands for in the text it matched.
pub(crate) type Holes<'a> = BTreeMap<&'a str, &'a str>;

/// Whether `c` is part of a Lean name or a number.
fn of_name(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '.' | '\'' | '«' | '»')
}

/// Splits `s` after the characters at its start that are part of a name.
fn name(s: &str) -> (&str, &str) {
    s.split_at(s.find(|c| !of_name(c)).unwrap_or(s.len()))
}

/// Matches the line `text` against `pattern`, where a hole stands for one
/// name, the same wherever it is written.
fn line<'a>(mut text: &'a str, mut pattern: &'a str, holes: &mut Holes<'a>) -> Option<()> {
    while let Some((literal, rest)) = pattern.split_once('$') {
        let after = text.strip_prefix(literal)?;
        let end = rest
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(rest.len());
        let (hole, tail) = rest.split_at(end);
        let (value, left) = name(after);
        if value.is_empty() || *holes.entry(hole).or_insert(value) != value {
            return None;
        }
        text = left;
        pattern = tail;
    }
    (text == pattern).then_some(())
}

/// Matches the lines of `text` against those of `pattern`, both without
/// their indentation and their empty lines: what each hole stands for,
/// where every line matches.
pub(crate) fn matched<'a>(text: &'a str, pattern: &'a str) -> Option<Holes<'a>> {
    let lines = |s: &'a str| s.lines().map(str::trim).filter(|l| !l.is_empty());
    let (mut found, mut wanted) = (lines(text), lines(pattern));
    let mut holes = Holes::new();
    loop {
        match (found.next(), wanted.next()) {
            (Some(t), Some(p)) => line(t, p, &mut holes)?,
            (None, None) => return Some(holes),
            _ => return None,
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    #[test]
    fn each_hole_stands_for_one_name() {
        let text = "  let t1 : Ptr ← Mem.load Ptr str_p\n\n    let t12 : U8 ← Mem.load U8 t1\n";
        let holes = matched(
            text,
            "let $p : Ptr ← Mem.load Ptr $copy\nlet $x : U8 ← Mem.load U8 $p",
        )
        .unwrap();
        assert_eq!(
            holes,
            BTreeMap::from([("p", "t1"), ("copy", "str_p"), ("x", "t12")])
        );
        // The same hole for two names, and a name longer than the hole's.
        let swapped = "let $p : Ptr ← Mem.load Ptr $copy\nlet $x : U8 ← Mem.load U8 $x";
        assert_eq!(matched(text, swapped), None);
        assert_eq!(matched("f t1 t12", "f $a $a"), None);
        assert!(matched("f t1 t1", "f $a $a").is_some());
    }

    #[test]
    fn every_line_is_matched() {
        assert_eq!(matched("a\nb", "a"), None);
        assert_eq!(matched("a", "a\nb"), None);
        assert_eq!(matched("a c", "a"), None);
        assert_eq!(matched("a", "a $x"), None);
        let f = matched(
            "let t8 : I8 ← Misc.Ctype_h.mp_tolower fuel x",
            "let $r : I8 ← $f fuel x",
        );
        assert_eq!(f.unwrap().get("f"), Some(&"Misc.Ctype_h.mp_tolower"));
    }
}
