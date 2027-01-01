//! Planted bugs: small changes to the text of one C function. A check that
//! reports agreement on the original must report a difference on these, or
//! its agreement shows little.

use crate::check::input::Rng;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Mutant {
    pub(crate) line: usize,
    pub(crate) column: usize,
    /// The kind of change: `comparison`, `arithmetic`, `constant`,
    /// `logical`, `statement`.
    pub(crate) operator: &'static str,
    pub(crate) before: String,
    pub(crate) after: String,
    /// The whole file with the change applied.
    pub(crate) source: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Ident,
    Number,
    Punct,
    /// A string or character literal: never changed, but it ends an operand.
    Literal,
}

#[derive(Debug, Clone, Copy)]
struct Token<'a> {
    kind: Kind,
    text: &'a str,
    start: usize,
    line: usize,
    column: usize,
}

const PUNCT3: &[&str] = &["<<=", ">>=", "..."];
const PUNCT2: &[&str] = &[
    "->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "+=", "-=", "*=", "/=", "%=",
    "&=", "|=", "^=", "##",
];

/// The tokens of a C file. Comments, preprocessor lines and the insides of
/// literals yield no tokens, so no change is made there.
fn tokens(src: &str) -> Vec<Token<'_>> {
    let mut out = Vec::new();
    let (mut rest, mut line, mut line_start) = (src, 1, 0);
    let mut at_line_start = true;
    while let Some((kind, len)) = lexeme(rest, at_line_start) {
        let start = src.len() - rest.len();
        let (text, after) = rest.split_at_checked(len).unwrap_or((rest, ""));
        if let Some(kind) = kind {
            out.push(Token {
                kind,
                text,
                start,
                line,
                column: start - line_start + 1,
            });
        }
        at_line_start = kind.is_none() && (at_line_start || text == "\n");
        line += text.matches('\n').count();
        line_start = text.rfind('\n').map_or(line_start, |last| start + last + 1);
        rest = after;
    }
    out
}

/// What C text starts with, and its length in bytes: a token of some kind,
/// or white space, a comment or a directive, which are none.
fn lexeme(text: &str, at_line_start: bool) -> Option<(Option<Kind>, usize)> {
    let c = text.chars().next()?;
    let while_ = |keep: fn(char) -> bool| text.find(|x| !keep(x)).unwrap_or(text.len());
    Some(match c {
        _ if text.starts_with("//") => (None, while_(|x| x != '\n')),
        _ if text.starts_with("/*") => (None, comment(text)),
        '#' if at_line_start => (None, directive(text)),
        '"' | '\'' => (Some(Kind::Literal), literal(text, c)),
        '0'..='9' => {
            let len = while_(|x| x.is_ascii_alphanumeric() || x == '.' || x == '_');
            (Some(Kind::Number), len)
        }
        _ if c.is_ascii_whitespace() => (None, 1),
        _ if c.is_ascii_alphabetic() || c == '_' => {
            let len = while_(|x| x.is_ascii_alphanumeric() || x == '_');
            (Some(Kind::Ident), len)
        }
        _ => {
            let long = PUNCT3.iter().chain(PUNCT2).find(|p| text.starts_with(**p));
            let len = long.map_or_else(|| c.len_utf8(), |p| p.len());
            (Some(Kind::Punct), len)
        }
    })
}

/// The length of the `/* .. */` that `text` starts with.
fn comment(text: &str) -> usize {
    let after_open = text.get(2..).and_then(|t| t.split_once("*/"));
    text.len() - after_open.map_or(0, |(_, after)| after.len())
}

/// The length of the directive that `text` starts with. It runs to the end
/// of the line, or further when the line ends in a backslash.
fn directive(text: &str) -> usize {
    text.match_indices('\n')
        .map(|(i, _)| i)
        .find(|i| !text.get(..*i).is_some_and(|line| line.ends_with('\\')))
        .unwrap_or(text.len())
}

/// The length of the string or character literal that `text` starts with,
/// opened by `quote`.
fn literal(text: &str, quote: char) -> usize {
    let mut escaped = false;
    text.char_indices()
        .skip(1)
        .find(|(_, c)| {
            let ends = !escaped && (*c == quote || *c == '\n');
            escaped = !escaped && *c == '\\';
            ends
        })
        .map_or(text.len(), |(i, _)| i + 1)
}

fn swap(text: &str) -> Option<(&'static str, &'static str)> {
    Some(match text {
        "<" => ("comparison", "<="),
        "<=" => ("comparison", "<"),
        ">" => ("comparison", ">="),
        ">=" => ("comparison", ">"),
        "==" => ("comparison", "!="),
        "!=" => ("comparison", "=="),
        "&&" => ("logical", "||"),
        "||" => ("logical", "&&"),
        "+=" => ("arithmetic", "-="),
        "-=" => ("arithmetic", "+="),
        "++" => ("arithmetic", "--"),
        "--" => ("arithmetic", "++"),
        "<<" => ("arithmetic", ">>"),
        ">>" => ("arithmetic", "<<"),
        "/" => ("arithmetic", "*"),
        "%" => ("arithmetic", "/"),
        _ => return None,
    })
}

/// `+` and `-` are changed only where they are binary: after an operand.
fn binary_swap(text: &str, prev: Option<&Token<'_>>) -> Option<(&'static str, &'static str)> {
    let after_operand = prev.is_some_and(|p| {
        matches!(p.kind, Kind::Ident | Kind::Number | Kind::Literal)
            && !matches!(p.text, "return" | "case" | "sizeof")
            || matches!(p.text, ")" | "]")
    });
    match text {
        "+" if after_operand => Some(("arithmetic", "-")),
        "-" if after_operand => Some(("arithmetic", "+")),
        _ => None,
    }
}

/// An integer constant one larger, in the notation it was written in.
fn bump(text: &str) -> Option<String> {
    if let Some(h) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        let v = u64::from_str_radix(h, 16).ok()?;
        return Some(format!("0x{:x}", v.checked_add(1)?));
    }
    if text.len() > 1 && text.starts_with('0') {
        let v = u64::from_str_radix(text, 8).ok()?;
        return Some(format!("0{:o}", v.checked_add(1)?));
    }
    let v: u64 = text.parse().ok()?;
    Some(v.checked_add(1)?.to_string())
}

const NOT_DROPPED: &[&str] = &[
    "return", "goto", "case", "default", "else", "for", "if", "while", "do", "switch", "struct",
    "union", "enum", "static", "const", "typedef", "extern", "register", "volatile", "unsigned",
    "signed", "int", "char", "long", "short", "float", "double", "void", "bool", "_Bool",
];

/// A statement on one line of its own that is not a declaration: its first
/// and last token index, when `first` starts one.
fn droppable(toks: &[Token<'_>], first: usize) -> Option<usize> {
    let t = toks.get(first)?;
    let prev = first.checked_sub(1).and_then(|i| toks.get(i));
    // After `)` or `else` on an earlier line, the statement is the body of
    // an `if`, a loop or an `else`, and `;` in its place is still one.
    if prev.is_some_and(|p| {
        p.line == t.line || !matches!(p.text, ";" | "{" | "}" | ":" | ")" | "else")
    }) {
        return None;
    }
    if t.kind != Kind::Ident && !matches!(t.text, "*" | "++" | "--" | "(") {
        return None;
    }
    if NOT_DROPPED.contains(&t.text) {
        return None;
    }
    let last = (first..toks.len()).find(|i| toks.get(*i).is_some_and(|x| x.text == ";"))?;
    let end = toks.get(last)?;
    if end.line != t.line || toks.get(last + 1).is_some_and(|n| n.line == t.line) {
        return None;
    }
    let body = toks.get(first..last)?;
    // `type name ...` and `type *name ...` declare; an expression statement
    // never starts with two names.
    let declares = matches!(body, [a, b, ..] if a.kind == Kind::Ident
        && (b.kind == Kind::Ident
            || (b.text == "*" && matches!(body.get(2), Some(c) if c.kind == Kind::Ident)
                && !body.iter().any(|x| x.text == "=" ) )));
    let effect = body.len() == 1
        || body.iter().any(|x| {
            matches!(
                x.text,
                "=" | "("
                    | "++"
                    | "--"
                    | "+="
                    | "-="
                    | "*="
                    | "/="
                    | "%="
                    | "&="
                    | "|="
                    | "^="
                    | "<<="
                    | ">>="
            )
        });
    (!declares && effect && !body.iter().any(|x| matches!(x.text, "{" | "}"))).then_some(last)
}

/// A change to the text: (operator, start, end, replacement, line, column).
type Edit = (&'static str, usize, usize, String, usize, usize);

/// The changes the token `t`, at `i` in `toks`, offers.
fn token_edits(toks: &[Token<'_>], i: usize, t: &Token<'_>) -> Vec<Edit> {
    let mut edits = Vec::new();
    let end = t.start + t.text.len();
    let prev = i.checked_sub(1).and_then(|p| toks.get(p));
    match t.kind {
        Kind::Punct => {
            if let Some((op, to)) = swap(t.text).or_else(|| binary_swap(t.text, prev)) {
                edits.push((op, t.start, end, to.to_owned(), t.line, t.column));
            }
        }
        Kind::Number => {
            if let Some(to) = bump(t.text) {
                edits.push(("constant", t.start, end, to, t.line, t.column));
            }
        }
        Kind::Ident | Kind::Literal => {}
    }
    if let Some(last) = droppable(toks, i)
        && let Some(l) = toks.get(last)
    {
        edits.push((
            "statement",
            t.start,
            l.start + 1,
            ";".to_owned(),
            t.line,
            t.column,
        ));
    }
    edits
}

/// Every single change the operators make to the function that occupies
/// `lines` lines from `first_line`; at most `cap` of them, chosen by a
/// generator seeded with `seed` and the function's position.
pub(crate) fn mutants(
    src: &str,
    first_line: usize,
    lines: usize,
    cap: usize,
    seed: u64,
) -> (usize, Vec<Mutant>) {
    let toks = tokens(src);
    let in_fn = |t: &Token<'_>| t.line >= first_line && t.line < first_line + lines;
    let Some(body_start) = toks.iter().position(|t| in_fn(t) && t.text == "{") else {
        return (0, Vec::new());
    };
    let mut edits: Vec<Edit> = Vec::new();
    for (i, t) in toks.iter().enumerate().skip(body_start + 1) {
        if !in_fn(t) {
            break;
        }
        edits.extend(token_edits(&toks, i, t));
    }
    let candidates = edits.len();
    if cap > 0 && edits.len() > cap {
        // A partial Fisher-Yates shuffle picks `cap` without favouring the
        // start of the function; the order of the text is restored after.
        let mut rng = Rng::new(seed, &format!("mutants@{first_line}"));
        for i in 0..cap {
            let j = i + usize::try_from(rng.below((edits.len() - i) as u64)).unwrap_or(0);
            edits.swap(i, j);
        }
        edits.truncate(cap);
        edits.sort_by_key(|e| e.1);
    }
    let out = edits
        .into_iter()
        .filter_map(|(operator, start, end, to, line, column)| {
            let before = src.get(start..end)?.to_owned();
            let source = format!("{}{to}{}", src.get(..start)?, src.get(end..)?);
            Some(Mutant {
                line,
                column,
                operator,
                before,
                after: to,
                source,
            })
        })
        .collect();
    (candidates, out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SRC: &str = "#include <a.h>\n#define N 10 < 3\nint g(int a) { return a < 1; }\n/* x < y */\nint f(int a, int b)\n{\n    // a > b\n    int n = 0;\n    char *s = \"a < b\";\n    if (a <= b && a != -3)\n        n += a + b;\n    n++;\n    g(n);\n    for (int i = 0; i < 0x10; i++)\n        n = n * 2;\n    return n;\n}\nint h(int a) { return a > 2; }\n";

    fn all() -> Vec<Mutant> {
        mutants(SRC, 5, 13, 0, 1).1
    }

    #[test]
    fn changes_stay_inside_the_function_and_outside_comments_and_strings() {
        let ms = all();
        assert!(!ms.is_empty());
        for m in &ms {
            assert!((6..=17).contains(&m.line), "{m:?}");
            assert!(m.line != 7 && m.line != 9, "{m:?}");
            // Exactly one place differs, and the other functions are intact.
            assert!(m.source.contains("int g(int a) { return a < 1; }"));
            assert!(m.source.contains("int h(int a) { return a > 2; }"));
            assert!(m.source.contains("\"a < b\""));
            assert_ne!(m.source, SRC);
        }
    }

    #[test]
    fn each_operator_produces_its_changes() {
        let ms = all();
        let has = |op: &str, before: &str, after: &str, line: usize| {
            ms.iter().any(|m| {
                m.operator == op && m.before == before && m.after == after && m.line == line
            })
        };
        assert!(has("comparison", "<=", "<", 10));
        assert!(has("comparison", "!=", "==", 10));
        assert!(has("logical", "&&", "||", 10));
        assert!(has("arithmetic", "+=", "-=", 11));
        assert!(has("arithmetic", "+", "-", 11));
        assert!(has("arithmetic", "++", "--", 12));
        assert!(has("constant", "0", "1", 8));
        assert!(has("constant", "0x10", "0x11", 14));
        assert!(has("statement", "n++;", ";", 12));
        assert!(has("statement", "g(n);", ";", 13));
        assert!(has("statement", "n += a + b;", ";", 11));
        // A unary minus is not a subtraction, and a declaration is not dropped.
        assert!(!ms.iter().any(|m| m.before == "-" && m.line == 10));
        assert!(!ms.iter().any(|m| m.operator == "statement" && m.line == 8));
        assert!(!ms.iter().any(|m| m.operator == "statement" && m.line == 16));
    }

    #[test]
    fn the_cap_limits_the_number_and_is_repeatable() {
        let (candidates, a) = mutants(SRC, 5, 13, 5, 1);
        let (_, b) = mutants(SRC, 5, 13, 5, 1);
        assert!(candidates > 5);
        assert_eq!(a.len(), 5);
        assert_eq!(a, b);
    }

    /// Comments, directives and literals that end in unusual ways, every
    /// operator, and statements that may and may not be dropped.
    const TRICKY: &str = r#"#define A 1 < 2
int f(int a, int *p)
{
    /* 1 * 2 / 3
       4 */ a <<= 1; a = a << 2;
    /*/ 5 */ a = a >> 3;
#define B 6 \
    + 7
    a = 8 # 9;
    char c = '\''; char *s = "\" 1 < 2";
    a -= 10 - -11; a--; a = a / 12 % 13;
    --a;
    *p = 010 + 0X1f;
    (void)a;
    T *q;
    T *r = p;
    T u;
    a;
    a + b;
    a = (b) - c[0] - 1.5;
    if (a > 1 || a >= 2 || a == 3)
        g();
    else
        h();
    while (a) g();
    return - 1;
    case -2: a = 18446744073709551615;
    for (;;) { g(); }
    a = b +
        c;
    a = {1};
    x: a ^= sizeof - 1;
}
"#;

    #[test]
    fn every_change_of_a_tricky_function() {
        let (_, ms) = mutants(TRICKY, 2, 32, 0, 1);
        let found: Vec<String> = ms
            .iter()
            .map(|m| format!("{}:{} {} -> {}", m.line, m.column, m.before, m.after))
            .collect();
        assert_eq!(found, TRICKY_CHANGES);
    }

    const TRICKY_CHANGES: &[&str] = &[
        "5:19 1 -> 2",
        "5:28 << -> >>",
        "5:31 2 -> 3",
        "6:14 a = a >> 3; -> ;",
        "6:20 >> -> <<",
        "6:23 3 -> 4",
        "9:5 a = 8 # 9; -> ;",
        "9:9 8 -> 9",
        "9:13 9 -> 10",
        "11:7 -= -> +=",
        "11:10 10 -> 11",
        "11:13 - -> +",
        "11:16 11 -> 12",
        "11:21 -- -> ++",
        "11:31 / -> *",
        "11:33 12 -> 13",
        "11:36 % -> /",
        "11:38 13 -> 14",
        "12:5 -- -> ++",
        "12:5 --a; -> ;",
        "13:5 *p = 010 + 0X1f; -> ;",
        "13:10 010 -> 011",
        "13:14 + -> -",
        "13:16 0X1f -> 0x20",
        "14:5 (void)a; -> ;",
        "16:5 T *r = p; -> ;",
        "18:5 a; -> ;",
        "19:7 + -> -",
        "20:5 a = (b) - c[0] - 1.5; -> ;",
        "20:13 - -> +",
        "20:17 0 -> 1",
        "20:20 - -> +",
        "21:11 > -> >=",
        "21:13 1 -> 2",
        "21:15 || -> &&",
        "21:20 >= -> >",
        "21:23 2 -> 3",
        "21:25 || -> &&",
        "21:30 == -> !=",
        "21:33 3 -> 4",
        "22:9 g(); -> ;",
        "24:9 h(); -> ;",
        "26:14 1 -> 2",
        "27:11 2 -> 3",
        "29:11 + -> -",
        "31:10 1 -> 2",
        "32:5 x: a ^= sizeof - 1; -> ;",
        "32:22 1 -> 2",
    ];

    #[test]
    fn a_quote_after_a_backslash_does_not_end_a_string_but_after_two_it_does() {
        let src = "int f(int a[3])\n{\n    g(\"\\\" < 1\");\n    return h(\"\\\\\") < a[2];\n}\n";
        let found: Vec<(usize, String)> = mutants(src, 1, 5, 0, 1)
            .1
            .into_iter()
            .filter(|m| m.operator != "statement")
            .map(|m| (m.line, m.before))
            .collect();
        // Nothing of the parameters, and nothing inside the strings.
        assert_eq!(found, [(4, "<".to_owned()), (4, "2".to_owned())]);
    }
}
