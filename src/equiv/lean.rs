//! Reads the headers and bodies of the Lean definitions on both sides: the
//! project Achates emitted for the C, and the file Aeneas wrote for the
//! Rust. Only the shapes those two generators write are recognised; this
//! is not a Lean parser.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

/// One `def` or `axiom`.
#[derive(Debug, Clone)]
pub(crate) struct Def {
    /// Fully qualified name.
    pub(crate) name: String,
    /// Explicit parameters as (name, type).
    pub(crate) params: Vec<(String, String)>,
    /// The type after the last top-level colon, such as `M I32` or
    /// `Result Std.I32`.
    pub(crate) ret: String,
    pub(crate) body: String,
    pub(crate) axiom: bool,
    /// The definition as written, header and body: what the cache key
    /// hashes.
    pub(crate) text: String,
}

impl Def {
    /// Calls itself, so unfolding it does not terminate: a loop that
    /// Aeneas turned into recursion, or a C function recursive in its fuel.
    pub(crate) fn recursive(&self) -> bool {
        self.body.contains("partial_fixpoint")
            || self.body.contains("termination_by")
            || tokens(&self.body).any(|t| t == self.name || self.name.ends_with(&format!(".{t}")))
    }

    /// Has an `if`, a `match`, or a bind (`←`): a step that can fail,
    /// which the tiers' rewriting turns into an `if`.
    pub(crate) fn branches(&self) -> bool {
        self.body.contains('←') || tokens(&self.body).any(|t| t == "if" || t == "match")
    }

    /// The places where two paths of the body meet with a variable set
    /// differently: an `if` statement with an assignment (`x := ..`)
    /// directly under it, and an `if` that is a value (`:= (if ..`). A
    /// script that runs each path apart runs what follows once for each,
    /// so the count is the exponent of its work.
    pub(crate) fn merges(&self) -> usize {
        let lines: Vec<(usize, &str)> = self
            .body
            .lines()
            .map(|l| (l.len() - l.trim_start().len(), l.trim()))
            .filter(|(_, l)| !l.is_empty())
            .collect();
        let assigns = |l: &str| {
            l.split_once(" := ").is_some_and(|(v, _)| {
                !v.is_empty() && v.chars().all(|c| c.is_alphanumeric() || c == '_')
            })
        };
        let mut n = 0;
        for (i, (ind, l)) in lines.iter().enumerate() {
            n += l.matches(":= (if ").count();
            if !(l.starts_with("if ") && l.ends_with("then")) {
                continue;
            }
            let under = lines
                .iter()
                .skip(i + 1)
                .take_while(|(j, m)| j > ind || (j == ind && m.starts_with("else")));
            n += usize::from(under.into_iter().any(|(j, m)| *j == ind + 2 && assigns(m)));
        }
        n
    }
}

/// The identifiers of `text`, with their dots.
fn tokens(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.' || c == '\''))
        .filter(|t| !t.is_empty())
}

/// Splits a header's parameter part into its bracketed groups.
fn groups(s: &str) -> (Vec<String>, String) {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut cur = String::new();
    let mut rest = String::new();
    let mut chars = s.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        if depth == 0 {
            if c == '(' || c == '[' || c == '{' {
                depth = 1;
                cur.clear();
                cur.push(c);
                continue;
            }
            if c == ':' {
                s.get(i + 1..).unwrap_or("").trim().clone_into(&mut rest);
                break;
            }
            continue;
        }
        cur.push(c);
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth -= 1;
                if depth == 0 {
                    out.push(std::mem::take(&mut cur));
                }
            }
            _ => {}
        }
        let _ = chars.peek();
    }
    (out, rest)
}

fn header_end(line: &str) -> bool {
    line.trim_end().ends_with(":= do") || line.trim_end().ends_with(":=") || line.contains(" := ")
}

/// Every `def` and `axiom` of one file, under the namespaces it opens.
pub(crate) fn parse(text: &str) -> Vec<Def> {
    let lines: Vec<&str> = text.lines().collect();
    let mut ns: Vec<String> = Vec::new();
    let mut defs = Vec::new();
    let mut i = 0;
    while let Some(line) = lines.get(i) {
        let Some(axiom) = declaration(line, &mut ns) else {
            i += 1;
            continue;
        };
        let (header, body_start) = header_of(&lines, i, axiom);
        let (body, j) = body_of(&lines, body_start);
        let (short, params, ret) = signature(&header, axiom);
        let mut full = ns.join(".");
        if !full.is_empty() {
            full.push('.');
        }
        full.push_str(short);
        let source = lines.get(i..j).unwrap_or_default().join("\n");
        defs.push(Def {
            name: full,
            params,
            ret,
            body,
            axiom,
            text: source,
        });
        i = j;
    }
    defs
}

/// Whether `line` starts an axiom (`Some(true)`) or a definition
/// (`Some(false)`); a line that opens or closes a namespace updates `ns`.
fn declaration(line: &str, ns: &mut Vec<String>) -> Option<bool> {
    if let Some(n) = line.strip_prefix("namespace ") {
        ns.push(n.trim().to_owned());
        None
    } else if line.starts_with("end ") && !ns.is_empty() {
        ns.pop();
        None
    } else if after_attrs(line).starts_with("def ") {
        Some(false)
    } else if line.starts_with("axiom ") {
        Some(true)
    } else {
        None
    }
}

/// `line` after the attributes Aeneas writes on the line of a short
/// definition (`@[global_simps, irreducible] def stream_h.STREAM_OK ..`):
/// the same constant over two lines is a `def` line of its own.
fn after_attrs(line: &str) -> &str {
    line.strip_prefix("@[")
        .and_then(|l| l.split_once("] "))
        .map_or(line, |(_, rest)| rest)
}

/// The header of the definition at line `i`, its lines joined, and the
/// line after it.
fn header_of(lines: &[&str], i: usize, axiom: bool) -> (String, usize) {
    let mut header = String::new();
    let mut j = i;
    while let Some(l) = lines.get(j) {
        header.push(' ');
        header.push_str(l.trim());
        j += 1;
        let next_starts = lines
            .get(j)
            .is_none_or(|n| !n.starts_with(' ') || n.trim_start().starts_with("--"));
        if (!axiom && header_end(l)) || (axiom && next_starts) {
            break;
        }
    }
    (header, j)
}

/// The lines from `j` up to the next declaration, and the line after them.
fn body_of(lines: &[&str], mut j: usize) -> (String, usize) {
    const STARTS: &[&str] = &[
        "/--",
        "def ",
        "axiom ",
        "@[",
        "end ",
        "structure ",
        "inductive ",
        "theorem ",
    ];
    let mut body = String::new();
    while let Some(l) = lines.get(j) {
        if STARTS.iter().any(|p| l.starts_with(p)) {
            break;
        }
        body.push_str(l);
        body.push('\n');
        j += 1;
    }
    (body, j)
}

/// The short name, the explicit parameters and the return type a header
/// gives.
fn signature(header: &str, axiom: bool) -> (&str, Vec<(String, String)>, String) {
    let head = after_attrs(header.trim());
    let head = head
        .strip_prefix(if axiom { "axiom " } else { "def " })
        .unwrap_or(head);
    let head = head.split(" := ").next().unwrap_or(head);
    let head = head.strip_suffix(":= do").unwrap_or(head);
    let head = head.strip_suffix(":=").unwrap_or(head).trim();
    let (short, sig) = head.split_once(' ').unwrap_or((head, ""));
    let (gs, ret) = groups(sig);
    let mut params = Vec::new();
    for g in gs {
        // Instance arguments (`[Ext.x]`) are skipped: `status.json` lists
        // the externals.
        if let Some(inner) = g.strip_prefix('(').and_then(|g| g.strip_suffix(')'))
            && let Some((n, t)) = inner.split_once(" : ")
        {
            for n in names(n) {
                params.push((n, t.trim().to_owned()));
            }
        }
    }
    (short, params, ret)
}

/// The names of one binder group: words, where a name in guillemets
/// (`«variadic args»`, the variadic arguments of a C function) may hold
/// spaces.
fn names(group: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = group.trim();
    while !rest.is_empty() {
        let end = if rest.starts_with('«') {
            rest.find('»').map_or(rest.len(), |k| k + '»'.len_utf8())
        } else {
            rest.find(char::is_whitespace).unwrap_or(rest.len())
        };
        let (name, after) = rest.split_at(end);
        out.push(name.to_owned());
        rest = after.trim_start();
    }
    out
}

/// The definitions of `defs` that `name` reaches through its body,
/// transitively, `name` included. A body names a definition either fully
/// or relative to one of the namespaces `prefixes` lists.
pub(crate) fn reach(
    defs: &BTreeMap<String, Def>,
    name: &str,
    prefixes: &[&str],
) -> BTreeSet<String> {
    reach_until(defs, name, prefixes, &|_| false)
}

/// The namespaces a body of the definition `n` may name a definition
/// relative to: those `prefixes` lists, and each that encloses `n`'s own,
/// as Lean resolves names.
fn scopes(n: &str, prefixes: &[&str]) -> Vec<String> {
    let mut scopes: Vec<String> = prefixes.iter().map(|p| (*p).to_owned()).collect();
    let mut ns = n;
    while let Some((outer, _)) = ns.rsplit_once('.') {
        scopes.push(outer.to_owned());
        ns = outer;
    }
    scopes
}

/// The definitions of `defs` that the text `body`, written in the
/// definition `name`, names itself, as Lean resolves the names there.
pub(crate) fn named_in(defs: &BTreeMap<String, Def>, name: &str, body: &str) -> BTreeSet<String> {
    let scopes = scopes(name, &[]);
    let mut out = BTreeSet::new();
    for t in tokens(body) {
        let candidates =
            std::iter::once(t.to_owned()).chain(scopes.iter().map(|p| format!("{p}.{t}")));
        out.extend(candidates.filter(|c| defs.contains_key(c)));
    }
    out
}

/// [`named_in`], each once, in the order `body` first names them, as Lean
/// resolves each name: itself, then under the innermost namespace first.
pub(crate) fn named_in_order(defs: &BTreeMap<String, Def>, name: &str, body: &str) -> Vec<String> {
    let scopes = scopes(name, &[]);
    let mut out: Vec<String> = Vec::new();
    for t in tokens(body) {
        let found = std::iter::once(t.to_owned())
            .chain(scopes.iter().map(|p| format!("{p}.{t}")))
            .find(|c| defs.contains_key(c));
        if let Some(c) = found
            && !out.contains(&c)
        {
            out.push(c);
        }
    }
    out
}

/// The identifiers of a body, each once: a body names each of its variables
/// many times, and every goal walks the same bodies again, so they are read
/// once a run.
fn body_names(body: &str) -> Rc<BTreeSet<String>> {
    thread_local! {
        static READ: RefCell<HashMap<String, Rc<BTreeSet<String>>>> = RefCell::default();
    }
    READ.with_borrow_mut(|read| {
        if let Some(names) = read.get(body) {
            return Rc::clone(names);
        }
        let names: Rc<BTreeSet<String>> = Rc::new(tokens(body).map(str::to_owned).collect());
        read.insert(body.to_owned(), Rc::clone(&names));
        names
    })
}

/// [`reach`], but through no definition `stop` holds of other than `name`
/// itself: those are reached, and what only they reach is not.
pub(crate) fn reach_until(
    defs: &BTreeMap<String, Def>,
    name: &str,
    prefixes: &[&str],
    stop: &dyn Fn(&str) -> bool,
) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut todo = vec![name.to_owned()];
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) || (n != name && stop(&n)) {
            continue;
        }
        let Some(d) = defs.get(&n) else { continue };
        let scopes = scopes(&n, prefixes);
        for t in body_names(&d.body).iter() {
            let candidates =
                std::iter::once(t.clone()).chain(scopes.iter().map(|p| format!("{p}.{t}")));
            todo.extend(candidates.filter(|c| defs.contains_key(c) && !seen.contains(c)));
        }
    }
    seen
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    #[test]
    fn counts_the_places_where_paths_meet() {
        let defs = parse(include_str!("testdata/calls_c.lean"));
        let merges = |name: &str| {
            defs.iter()
                .find(|d| d.name.ends_with(name))
                .map(Def::merges)
        };
        // Two `if`s that set a variable, one with an `else`, and two
        // `if`s that are values.
        assert_eq!(merges(".bstr_splice"), Some(5));
        assert_eq!(merges(".bstr_startswith"), Some(0));
        // An `if` that only returns or only stores is not counted.
        let text = "namespace N\n\ndef f (fuel : Nat) (p : Ptr) : M I32 := do\n  \
            let t1 : Bool ← g fuel p\n  if t1 then\n    Mem.storeAgg p t1 8\n  \
            return 0\n\nend N\n";
        assert_eq!(parse(text).first().map(Def::merges), Some(0));
    }

    #[test]
    fn reads_an_emitted_c_definition() {
        let text = "namespace Misc.Misc.Bstr_c\n\n/-- C function. -/\n\
            def bstrcasecmp [Ext.strncasecmp] (fuel : Nat) (str1 : Agg) (str2 : Agg) : M I32 := do\n  \
            let x ← f\n  return x\n\nend Misc.Misc.Bstr_c\n";
        let defs = parse(text);
        let d = defs.first().unwrap();
        assert_eq!(d.name, "Misc.Misc.Bstr_c.bstrcasecmp");
        assert_eq!(d.params.len(), 3);
        assert_eq!(d.ret, "M I32");
        assert!(!d.recursive());
    }

    #[test]
    fn a_variadic_c_function_takes_its_arguments_as_one_parameter() {
        let text = "namespace Misc.Misc.Bstr_c\n\n/-- C function. -/\n\
            def bstr_xappend_asprintf [Ext.vsnprintf] (fuel : Nat) (talloc_ctx : Ptr) (s : Ptr) \
            (fmt : Ptr) («variadic args» : List VArg) : M I32 := do\n  \
            let x ← f\n  return x\n\nend Misc.Misc.Bstr_c\n";
        let defs = parse(text);
        let d = defs.first().unwrap();
        let names: Vec<&str> = d.params.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["fuel", "talloc_ctx", "s", "fmt", "«variadic args»"]);
        assert_eq!(d.params.last().map(|(_, t)| t.as_str()), Some("List VArg"));
    }

    #[test]
    fn reads_an_aeneas_definition_over_several_lines() {
        let text = "namespace rmpv_misc\n\n@[rust_loop]\ndef clib.memcmp_loop\n  \
            (a : Slice Std.U8) (b : Slice Std.U8) (n : Std.Usize) (i : Std.Usize) :\n  \
            Result Std.I32\n  := do\n  if i < n\n  then clib.memcmp_loop a b n i\n  \
            else ok 0#i32\npartial_fixpoint\n\n/-- doc -/\ndef clib.memcmp\n  \
            (a : Slice Std.U8) : Result (Std.I32 × (Slice Std.U8)) := do\n  \
            clib.memcmp_loop a a 0#usize 0#usize\n";
        let defs = parse(text);
        let l = defs.first().unwrap();
        assert_eq!(l.name, "rmpv_misc.clib.memcmp_loop");
        assert_eq!(l.params.len(), 4);
        assert_eq!(l.ret, "Result Std.I32");
        assert!(l.recursive());
        let m = defs.get(1).unwrap();
        assert_eq!(m.ret, "Result (Std.I32 × (Slice Std.U8))");
        let map: BTreeMap<String, Def> = defs.into_iter().map(|d| (d.name.clone(), d)).collect();
        let r = reach(&map, "rmpv_misc.clib.memcmp", &[]);
        assert!(r.contains("rmpv_misc.clib.memcmp_loop"));
    }

    #[test]
    fn a_constant_with_its_attributes_on_its_line_is_a_definition() {
        let text = "namespace rmpv_stream\n\n/-- doc -/\n\
            @[global_simps, irreducible] def stream_h.STREAM_OK : Std.I32 := 1#i32\n\n\
            /-- doc -/\n@[global_simps, irreducible]\ndef stream_h.STREAM_ERROR : Std.I32 := 0#i32\n\n\
            /-- doc -/\ndef s_open (s : Stream) : Result Std.I32 := do\n  \
            if s.ok then ok stream_h.STREAM_OK else ok stream_h.STREAM_ERROR\n\nend rmpv_stream\n";
        let map: BTreeMap<String, Def> = parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect();
        let ok = map
            .get("rmpv_stream.stream_h.STREAM_OK")
            .expect("the constant");
        assert_eq!(ok.ret, "Std.I32");
        assert!(ok.params.is_empty());
        let r = reach(&map, "rmpv_stream.s_open", &[]);
        assert!(r.contains("rmpv_stream.stream_h.STREAM_OK"));
        assert!(r.contains("rmpv_stream.stream_h.STREAM_ERROR"));
    }

    #[test]
    fn a_call_relative_to_an_enclosing_namespace_is_found() {
        let text = "namespace Misc.Misc.Ctype_h\n\ndef mp_isupper (fuel : Nat) (c : I8) : M I32 := do\n  \
            return 0\n\ndef mp_tolower (fuel : Nat) (c : I8) : M I8 := do\n  \
            let t1 : I32 ← Misc.Ctype_h.mp_isupper fuel c\n  return c\n\nend Misc.Misc.Ctype_h\n";
        let map: BTreeMap<String, Def> = parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect();
        let r = reach(&map, "Misc.Misc.Ctype_h.mp_tolower", &[]);
        assert!(r.contains("Misc.Misc.Ctype_h.mp_isupper"));
    }

    #[test]
    fn a_stop_is_reached_and_what_only_it_reaches_is_not() {
        let text = "namespace C\n\ndef c (fuel : Nat) : M I32 := do\n  return 0\n\n\
            def b (fuel : Nat) : M I32 := do\n  C.c fuel\n\n\
            def a (fuel : Nat) : M I32 := do\n  C.b fuel\n\nend C\n";
        let map: BTreeMap<String, Def> = parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect();
        let stop = |n: &str| n == "C.b";
        let names = |r: BTreeSet<String>| r.into_iter().collect::<Vec<_>>();
        assert_eq!(names(reach_until(&map, "C.a", &[], &stop)), ["C.a", "C.b"]);
        // The start itself is walked through even where it is a stop.
        assert_eq!(names(reach_until(&map, "C.b", &[], &stop)), ["C.b", "C.c"]);
        assert_eq!(reach(&map, "C.a", &[]).len(), 3);
    }

    #[test]
    fn a_step_that_can_fail_is_a_branch() {
        let text = "namespace C\n\n\
            def done (fuel : Nat) (state : I32) : M Bool := do\n  \
            let mut state_v : I32 := state\n  \
            return ((SInt.ofBool 32 (state_v == (3 : I32))) != 0)\n\n\
            def width (fuel : Nat) (val : I32) : M I32 := do\n  \
            let t1 : I32 ← SInt.shr val (SInt.toInt (6 : I32))\n  return t1\n\n\
            def test (c : Std.U8) : Result Bool := do\n  if c >= 65#u8\n  then ok true\n  else ok false\n\n\
            end C\n";
        let defs = parse(text);
        let branches: Vec<bool> = defs.iter().map(Def::branches).collect();
        assert_eq!(branches, vec![false, true, true]);
    }

    #[test]
    fn paths_meet_where_an_if_sets_a_variable() {
        let merges = |body: &str| {
            let text = format!("def f (a : Nat) : M Unit := do\n{body}\n");
            parse(&text).first().map(Def::merges)
        };
        let set = "  if a then\n    t_1 := 2\n";
        assert_eq!(merges(set), Some(1));
        assert_eq!(merges(&format!("{set}{set}")), Some(2));
        assert_eq!(merges("  if a then\n    g a\n  else\n    x := 2"), Some(1));
        assert_eq!(merges("  if a then\n    let x := 2"), Some(0));
        assert_eq!(merges("  if a then\n    if b then\n      x := 2"), Some(1));
        assert_eq!(merges("  if a then\n    g a\n  x := 2"), Some(0));
        assert_eq!(merges("  let x := (if a then 1 else 2)"), Some(1));
    }
}
