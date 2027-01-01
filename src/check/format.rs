//! Format strings for functions that take `printf` arguments: the formats
//! the check passes, and the arguments each one asks for.
//!
//! A function whose `...` (or `va_list`) reaches `vsnprintf` is checked
//! with a format from [`PRINTF`] and arguments of the types that format
//! asks for, so that every call is defined C as far as the types go. The
//! values are generated as for any parameter of those types.

/// The C type of one argument a format asks for, after the default
/// argument promotions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Arg {
    Int,
    UInt,
    Long,
    ULong,
    LongLong,
    ULongLong,
    Double,
    /// A NUL-terminated string.
    Str,
    /// An `int` field width or precision given as `*`.
    Star,
}

impl Arg {
    pub(crate) const fn c_type(self) -> &'static str {
        match self {
            Self::Int | Self::Star => "int",
            Self::UInt => "unsigned int",
            Self::Long => "long",
            Self::ULong => "unsigned long",
            Self::LongLong => "long long",
            Self::ULongLong => "unsigned long long",
            Self::Double => "double",
            Self::Str => "char *",
        }
    }

    /// The width and signedness of an integer argument.
    pub(crate) const fn int(self) -> Option<(u32, bool)> {
        match self {
            Self::Int | Self::Star => Some((32, true)),
            Self::UInt => Some((32, false)),
            Self::Long | Self::LongLong => Some((64, true)),
            Self::ULong | Self::ULongLong => Some((64, false)),
            Self::Double | Self::Str => None,
        }
    }

    /// The rank `VArg` names an integer argument's type by.
    pub(crate) const fn rank(self) -> &'static str {
        match self {
            Self::Long | Self::ULong => "long",
            Self::LongLong | Self::ULongLong => "long long",
            _ => "int",
        }
    }
}

/// The formats a `printf`-like function is called with: every flag, field
/// width and precision form, every length modifier the model covers, and
/// the formats `misc/` itself passes.
pub(crate) const PRINTF: &[&str] = &[
    "%d",
    "%i",
    "%5d",
    "%-5d|",
    "%05d",
    "%+d",
    "% d",
    "%.3d",
    "%.0d",
    "%hhd",
    "%hd",
    "%ld",
    "%lld",
    "%u",
    "%lu",
    "%llu",
    "%zu",
    "%x",
    "%X",
    "%#x",
    "%08x",
    "%o",
    "%#o",
    "%02X",
    "\\u%04x",
    "%hhx",
    "%hx",
    "%c",
    "\\%c",
    "%3c|",
    "%s",
    "%.3s",
    "%8s|",
    "%-8s|",
    "%s%s",
    "%f",
    "%.2f",
    "%.0f",
    "%#.0f",
    "%10.3f",
    "%-+12.4f|",
    "%010.2f",
    "%F",
    "%.17f",
    "%s%f%s",
    "%*d",
    "%-*d|",
    "%.*d",
    "%*.*s|",
    "%%",
    "",
    "plain text",
    "a%db%sc%fd",
    "%d %u %x %c %s %f",
];

/// What is left of a format string to read.
struct Cursor<'a>(&'a str);

impl<'a> Cursor<'a> {
    /// Moves past `c` if it is next.
    fn eat(&mut self, c: char) -> bool {
        let after = self.0.strip_prefix(c);
        self.0 = after.unwrap_or(self.0);
        after.is_some()
    }

    /// Moves past the characters that `keep` accepts and returns them.
    fn take_while(&mut self, keep: impl Fn(char) -> bool) -> &'a str {
        let after = self.0.trim_start_matches(keep);
        let taken = self.0.strip_suffix(after).unwrap_or_default();
        self.0 = after;
        taken
    }

    /// Moves past the length modifier and the conversion character and
    /// returns them.
    fn length_and_conversion(&mut self) -> (&'a str, Option<char>) {
        let len = self.take_while(|c| "hlzjt".contains(c));
        let mut chars = self.0.chars();
        let conv = chars.next();
        self.0 = chars.as_str();
        (len, conv)
    }
}

/// The arguments `fmt` asks for, in order.
pub(crate) fn printf_args(fmt: &str) -> Vec<Arg> {
    let mut cur = Cursor(fmt);
    let mut out = Vec::new();
    while let Some((_, conversion)) = cur.0.split_once('%') {
        cur = Cursor(conversion);
        cur.take_while(|c| "-+ #0".contains(c));
        if cur.eat('*') {
            out.push(Arg::Star);
        }
        cur.take_while(|c| c.is_ascii_digit());
        if cur.eat('.') {
            if cur.eat('*') {
                out.push(Arg::Star);
            }
            cur.take_while(|c| c.is_ascii_digit());
        }
        let (len, conv) = cur.length_and_conversion();
        out.extend(printf_arg(conv, len));
    }
    out
}

/// The argument a `printf` conversion `conv` with length modifier `len`
/// takes; `None` for `%%` and what the model does not cover.
fn printf_arg(conv: Option<char>, len: &str) -> Option<Arg> {
    let signed = matches!(conv, Some('d' | 'i'));
    Some(match (conv, len) {
        (Some('d' | 'i' | 'u' | 'o' | 'x' | 'X'), "l" | "z" | "j" | "t") => {
            if signed {
                Arg::Long
            } else {
                Arg::ULong
            }
        }
        (Some('d' | 'i' | 'u' | 'o' | 'x' | 'X'), "ll") => {
            if signed {
                Arg::LongLong
            } else {
                Arg::ULongLong
            }
        }
        (Some('d' | 'i' | 'c'), _) => Arg::Int,
        (Some('u' | 'o' | 'x' | 'X'), _) => Arg::UInt,
        (Some('s'), _) => Arg::Str,
        (Some('f' | 'F'), _) => Arg::Double,
        _ => return None,
    })
}

/// Which family of formats a function's arguments reach.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    /// `vsnprintf`: the arguments are values.
    Printf,
    /// `vsscanf`: the arguments are pointers to objects it stores into.
    Scanf,
}

impl Kind {
    pub(crate) const fn formats(self) -> &'static [&'static str] {
        match self {
            Self::Printf => PRINTF,
            Self::Scanf => SCANF,
        }
    }
}

/// The formats a `scanf`-like function is called with: the integer, text
/// and `%n` conversions the model covers, with widths, suppression, length
/// modifiers, white space and ordinary characters, and the shapes of the
/// formats mpv passes (`%u:%u%n`, `%x.%u`).
pub(crate) const SCANF: &[&str] = &[
    "%d",
    "%u",
    "%x",
    "%X",
    "%o",
    "%i",
    "%ld",
    "%lu",
    "%lld",
    "%llx",
    "%hd",
    "%hu",
    "%hhd",
    "%hhu",
    "%zu",
    "%jd",
    "%d%n",
    "%u:%u%n",
    "%u:%u:%u%n",
    "%x.%u",
    "%3d",
    "%2x%d",
    "%d %d",
    " %d",
    "%d,%d,%d",
    "abc%d",
    "%%%d",
    "%*d %d",
    "%c",
    "%d%c",
    "%7s",
    "%7s%n",
    "%3s%3s",
    "%n",
    "",
    "x%n",
    "%10d%n",
];

/// The object one `scanf` conversion stores into.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Target {
    /// The C type of the object, as `VaList.argPtr` compares it; `char`
    /// for the characters of `%c` and `%s`.
    pub(crate) pointee: &'static str,
    /// Bytes of the object.
    pub(crate) size: u64,
}

/// The objects `fmt` stores into, in order.
pub(crate) fn scanf_targets(fmt: &str) -> Vec<Target> {
    let mut cur = Cursor(fmt);
    let mut out = Vec::new();
    while let Some((_, conversion)) = cur.0.split_once('%') {
        cur = Cursor(conversion);
        let skip = cur.eat('*');
        let width: Option<u64> = cur.take_while(|c| c.is_ascii_digit()).parse().ok();
        let (len, conv) = cur.length_and_conversion();
        if let Some(t) = scanf_target(conv, len, width)
            && !skip
        {
            out.push(t);
        }
    }
    out
}

/// The object a `scanf` conversion `conv` with length modifier `len` and
/// field width `width` stores into; `None` for `%%` and what the model
/// does not cover.
fn scanf_target(conv: Option<char>, len: &str, width: Option<u64>) -> Option<Target> {
    let signed = matches!(conv, Some('d' | 'i' | 'n'));
    let int = |s: &'static str, u: &'static str, size: u64| Target {
        pointee: if signed { s } else { u },
        size,
    };
    Some(match (conv, len) {
        (Some('d' | 'i' | 'u' | 'o' | 'x' | 'X' | 'n'), "") => int("int", "unsigned int", 4),
        (Some('d' | 'i' | 'u' | 'o' | 'x' | 'X' | 'n'), "hh") => {
            int("signed char", "unsigned char", 1)
        }
        (Some('d' | 'i' | 'u' | 'o' | 'x' | 'X' | 'n'), "h") => int("short", "unsigned short", 2),
        (Some('d' | 'i' | 'u' | 'o' | 'x' | 'X' | 'n'), "l" | "z" | "j" | "t") => {
            int("long", "unsigned long", 8)
        }
        (Some('d' | 'i' | 'u' | 'o' | 'x' | 'X' | 'n'), "ll") => {
            int("long long", "unsigned long long", 8)
        }
        (Some('c'), _) => Target {
            pointee: "char",
            size: width.unwrap_or(1),
        },
        (Some('s'), _) => Target {
            pointee: "char",
            size: width.map_or(64, |w| w + 1),
        },
        _ => return None,
    })
}

/// A C string literal holding `s`.
pub(crate) fn c_literal(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formats_ask_for_their_arguments() {
        assert_eq!(printf_args("%d"), [Arg::Int]);
        assert_eq!(printf_args("%%"), []);
        assert_eq!(printf_args("%*.*s|"), [Arg::Star, Arg::Star, Arg::Str]);
        assert_eq!(
            printf_args("%zu %lld %hhx"),
            [Arg::ULong, Arg::LongLong, Arg::UInt]
        );
        assert_eq!(printf_args("a%db%sc%fd"), [Arg::Int, Arg::Str, Arg::Double]);
        assert_eq!(printf_args("\\%c"), [Arg::Int]);
        let t = scanf_targets("%u:%*d%7s%hhd%n");
        let p: Vec<(&str, u64)> = t.iter().map(|t| (t.pointee, t.size)).collect();
        assert_eq!(
            p,
            [
                ("unsigned int", 4),
                ("char", 8),
                ("signed char", 1),
                ("int", 4)
            ]
        );
        for f in PRINTF {
            let n = f.matches('%').count() - 2 * f.matches("%%").count();
            assert_eq!(
                printf_args(f).iter().filter(|a| **a != Arg::Star).count(),
                n,
                "{f}"
            );
        }
    }

    #[test]
    fn a_c_literal_escapes_what_would_end_it() {
        assert_eq!(c_literal(r#"a "b" \c"#), r#""a \"b\" \\c""#);
    }
}
