//! Where the views a callee leaves lie, as its caller states the callee's
//! theorem again. A caller that returns a callee's view, keeps it past a
//! store to its own locals, or pops the local it copied the callee's
//! argument into, needs to know that the view is not in its locals: it
//! points into the block one of the callee's `bstr` arguments points into
//! (`Equiv.SameBlock`), or, for a callee with no `bstr` argument, one of
//! its C string arguments (`Equiv.PtrBlock`, `bstr0`). A view in a pair
//! the callee returns says the same, and so does a `bstr` the callee
//! leaves in 16 bytes it was given to write (`Equiv.SlotView`); the steps
//! for those are in `Equiv/SlotView.lean`, with the rule that gives a
//! callee that reads the static objects their facts at the call. A
//! callee given one of its caller's own locals for a `bstr` it may
//! write, which the caller set to `(bstr){0}`, is stated for that
//! (`Equiv.NullBstrIn`), with the steps in `Equiv/LocalSlot.lean`. A
//! callee proved by the loop template proves the block of its view with
//! the leaf in `Equiv/ViewBlock.lean`.

use std::collections::{BTreeMap, BTreeSet};

use crate::equiv::calls::{self, Summary};
use crate::equiv::carry;
use crate::equiv::lean::Def;

/// The module of the steps for a view in a pair or in 16 bytes a callee
/// wrote, and for a caller that pops its locals after the call; and its
/// file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.SlotView", "Equiv/SlotView.lean");

/// The module of the steps for a result that may be `(bstr){0}` and for
/// a callee given NULL for the 16 bytes it may write; and its file.
pub(crate) const NULL_MODULE: (&str, &str) = ("Equiv.NullView", "Equiv/NullView.lean");

/// The module of the steps for a callee given one of its caller's own
/// locals, which holds `(bstr){0}`, for a `bstr` it may write; and its
/// file.
pub(crate) const LOCAL_MODULE: (&str, &str) = ("Equiv.LocalSlot", "Equiv/LocalSlot.lean");

/// The module of the leaf of a callee given NULL for the 16 bytes it fills
/// whatever they hold; and its file.
pub(crate) const REST_MODULE: (&str, &str) = ("Equiv.NullRest", "Equiv/NullRest.lean");

/// The module of the leaf of a loop callee whose view is stated with its
/// block (`view_block_leaf`); and its file.
pub(crate) const VIEW_BLOCK_MODULE: (&str, &str) = ("Equiv.ViewBlock", "Equiv/ViewBlock.lean");

/// The leaf of a loop callee's script stated with where its view lies.
const VIEW_BLOCK_LEAF: &str = "all_goals view_block_leaf";

/// A step of a script of the loop template.
const LOOP_RULE: &str = "\nloop_rule ";

/// A local that holds `(bstr){0}`, as the callee's statement says it.
const NULL_IN: &str = "Equiv.NullBstrIn";

/// Where a result that may be `(bstr){0}` lies, as the statement says it.
const OR_NULL_BLOCK: &str = "Equiv.SameBlockOrNull";

/// A result that may be `(bstr){0}`, in a pair or alone.
const OR_NULL: [&str; 2] = ["Equiv.IsBstrOrNull m' r y.1", "Equiv.IsBstrOrNull m' r y"];

/// A view result, as the statement ends it.
const VIEW: &str = "Equiv.IsBstr m' r y)";

/// A view in a pair result.
const PAIR_VIEW: &str = "Equiv.IsBstr m' r y.1";

/// A callee's theorem that assumes the static objects, whose caller frames
/// them to the call with the module's rule.
const STATICS: &str = "(h_statics : Equiv.StaticsReady ";

/// The callee's theorem `h` with where its views lie added; see the
/// module's documentation.
pub(crate) fn with_block(h: &Summary) -> Summary {
    let bstrs = named(&h.binders, " : Equiv.IsBstr m ");
    let cstrs = named(&h.binders, " : Equiv.IsCStr m ");
    let block = if !bstrs.is_empty() {
        format!("Equiv.SameBlock [{}] r", bstrs.join(", "))
    } else if !cstrs.is_empty() {
        format!("Equiv.PtrBlock [{}] r", cstrs.join(", "))
    } else {
        return h.clone();
    };
    let mut h = h.clone();
    let was = h.statement.clone();
    h = with_block_facts(h, &block, &bstrs);
    if h.statement != was {
        // Another selection's theorem does not say where the views lie: its
        // script proves the statement with them.
        if let Some(t) = h.restated.take() {
            h.tactic = t;
        } else if h.tactic.contains(LOOP_RULE) && was.contains(VIEW) && !bstrs.is_empty() {
            // The loop template's leaves, which the view's block leaves
            // open.
            h.tactic = format!("{}\n{VIEW_BLOCK_LEAF}", h.tactic);
        }
    }
    h
}

/// [`with_block`]'s facts added to `h`: `block` after its view, and for
/// the `bstr` arguments `bstrs`, after each fact of a view they hold.
fn with_block_facts(mut h: Summary, block: &str, bstrs: &[&str]) -> Summary {
    if h.statement.contains(VIEW) {
        let view = format!("Equiv.IsBstr m' r y ∧ {block})");
        h.statement = h.statement.replacen(VIEW, &view, 1);
    }
    if bstrs.is_empty() {
        return h;
    }
    let args = bstrs.join(", ");
    h.statement = after_fact(
        &h.statement,
        PAIR_VIEW,
        &format!("Equiv.SameBlock [{args}] r"),
    );
    if let Some(fact) = OR_NULL
        .iter()
        .find(|f| h.statement.contains(&format!("{f} ∧")) || h.statement.contains(&format!("{f})")))
    {
        let block = format!("{OR_NULL_BLOCK} [{args}] r");
        h.statement = after_fact(&h.statement, fact, &block);
    }
    for p in named(&h.binders, " : Equiv.BstrSlot m ") {
        let left = format!("Equiv.BstrIn m' {p} ");
        let Some(at) = h.statement.find(&left) else {
            continue;
        };
        // The fact ends with its slice: `y.2`, `y.2.1`.
        let rest = &h.statement[at + left.len()..];
        let slice = rest.split([' ', ')']).next().unwrap_or_default().to_owned();
        let fact = format!("{left}{slice}");
        let view = format!("Equiv.SlotView m' {p} [{args}]");
        h.statement = after_fact(&h.statement, &fact, &view);
    }
    h
}

/// The callee's theorem `h` ([`with_block`]'s) with where the view it
/// leaves behind a pointer ends: where the view of its one `bstr` argument
/// ended (`Equiv.SlotEnds`, `Equiv/SimOut.lean`). A caller that keeps a
/// pointer into the argument's bytes tells from it how far the view moved.
/// The script of the callee's theorem proves the statement with it.
pub(crate) fn with_end(mut h: Summary) -> Summary {
    let bstrs = named(&h.binders, " : Equiv.IsBstr m ");
    let [arg] = bstrs.as_slice() else {
        return h;
    };
    for p in named(&h.binders, " : Equiv.BstrSlot m ") {
        let view = format!("Equiv.SlotView m' {p} [{arg}]");
        let end = format!("Equiv.SlotEnds m' {p} {arg}");
        h.statement = after_fact(&h.statement, &view, &end);
    }
    h
}

/// The names the binders of type `ty` give their values, in order:
/// `str` of `(h_str : Equiv.IsBstr m str s_str)`.
fn named<'a>(binders: &'a str, ty: &str) -> Vec<&'a str> {
    binders
        .split(ty)
        .skip(1)
        .filter_map(|after| after.split_whitespace().next())
        .map(|w| w.trim_end_matches(')'))
        .collect()
}

/// `statement` with `added` after the first `fact` that a conjunction
/// or the result relation's end follows; unchanged if there is none.
fn after_fact(statement: &str, fact: &str, added: &str) -> String {
    for end in [" ∧", ")"] {
        let whole = format!("{fact}{end}");
        if statement.contains(&whole) {
            return statement.replacen(&whole, &format!("{fact} ∧ {added}{end}"), 1);
        }
    }
    statement.to_owned()
}

/// `h`, the theorem of `callee`, as the C function `c` uses it:
/// [`at_null`] for each pointer parameter that every call of `callee` in
/// `c` passes NULL, and [`at_local`] for each that every call passes a
/// local of `c` that `c` set to `(bstr){0}` (`mp_strip_ext`'s `&root`).
/// A local for 16 bytes the callee fills whatever they hold
/// (`Equiv.BstrSlot`, `mp_split_proto`'s `&r`) needs no other statement.
/// None where a call passes, for a `bstr` the callee may read before it
/// writes it, another local of `c` that is not a parameter's copy: no
/// step takes such a call yet.
pub(crate) fn at_calls(
    h: Summary,
    c: &Def,
    callee: &str,
    c_defs: &BTreeMap<String, Def>,
) -> Option<Summary> {
    let Some(d) = c_defs.get(callee) else {
        return Some(h);
    };
    let calls: Vec<Vec<String>> = c
        .body
        .lines()
        .map(str::trim)
        .filter(|l| calls::called(l, c, c_defs).iter().any(|n| *n == callee))
        .filter_map(|l| carry::call_args(l, callee))
        .collect();
    at_args(h, c, d, &calls)
}

/// [`at_calls`] for a callee of the first selection, `d`, that `c` calls
/// through an instance binder given its emitted definition
/// (`Ext.<name>.call`, which takes no fuel): `stream/`'s `mp_split_proto`
/// hands `bstr_split_tok` its local `&r` so.
pub(crate) fn at_linked_calls(h: Summary, c: &Def, d: &Def) -> Option<Summary> {
    let short = d.name.rsplit('.').next().unwrap_or(&d.name);
    let calls: Vec<Vec<String>> = c
        .body
        .lines()
        .filter_map(|l| l.split_once(&format!("Ext.{short}.call ")))
        .map(|(_, after)| carry::words(after))
        .collect();
    at_args(h, c, d, &calls)
}

/// [`at_calls`] given the arguments after `fuel` of each call of `d`.
fn at_args(h: Summary, c: &Def, d: &Def, calls: &[Vec<String>]) -> Option<Summary> {
    let locals = own_locals(c);
    let mut h = h;
    // The callee's parameters start with `fuel`.
    for (i, (p, _)) in d.params.iter().enumerate().skip(1) {
        let args = || calls.iter().map(move |args| args.get(i - 1));
        if writes(&h, p) && args().any(|a| a.is_some_and(|a| locals.contains(a))) {
            // 16 bytes the callee may fill whatever they hold
            // (`Equiv.BstrSlot`): the local's block is one, which the
            // caller reads and pops with the module's steps.
            if h.binders
                .contains(&format!("(h_{p} : Equiv.BstrSlot m {p})"))
            {
                if !h.imports.iter().any(|i| i == LOCAL_MODULE.0) {
                    h.imports.push(LOCAL_MODULE.0.to_owned());
                }
                continue;
            }
            let set = args().all(|a| a.is_some_and(|a| locals.contains(a) && zeroed(c, a)));
            h = set.then(|| at_local(&h, p)).flatten()?;
            continue;
        }
        let null = !calls.is_empty() && args().all(|a| a.is_some_and(|a| a == "Ptr.null"));
        if let Some(at) = null.then(|| at_null(&h, p)).flatten() {
            h = at;
        }
    }
    Some(h)
}

/// Whether the theorem `h` has its parameter `p` hold a `bstr` the callee
/// may write (`Equiv.BstrIn`, `Equiv.BstrSlot`).
fn writes(h: &Summary, p: &str) -> bool {
    h.binders.contains(&format!("(h_{p} : Equiv.BstrIn m {p} "))
        || h.binders
            .contains(&format!("(h_{p} : Equiv.BstrSlot m {p})"))
}

/// The blocks the C function `c` makes for its locals (`let x ←
/// Mem.alloca ..`), but not the copies of its parameters (`<param>_p`),
/// which hold the parameters' views.
fn own_locals(c: &Def) -> BTreeSet<String> {
    c.body
        .lines()
        .filter_map(|l| {
            let l = l.trim().strip_prefix("let ")?;
            let (x, _) = l
                .strip_prefix("mut ")
                .unwrap_or(l)
                .split_once(" ← Mem.alloca ")?;
            x.split(" : ").next().map(str::to_owned)
        })
        .filter(|x| !c.params.iter().any(|(p, _)| *x == format!("{p}_p")))
        .collect()
}

/// Whether the C function `c` sets its local `x` to `(bstr){0}`: a NULL
/// pointer, then 8 zero bytes after it.
fn zeroed(c: &Def, x: &str) -> bool {
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    lines.windows(3).any(|w| {
        let [store, add, zero] = w else {
            return false;
        };
        let len = add
            .strip_prefix("let ")
            .and_then(|l| l.split_once(" : Ptr ← "))
            .filter(|(_, add)| *add == format!("Ptr.add {x} 1 8"));
        *store == format!("Mem.store {x} Ptr.null")
            && len.is_some_and(|(t, _)| *zero == format!("Mem.zero {t} 8"))
    })
}

/// The callee's theorem `h` where its caller passes, for the parameter
/// `p` that the theorem has hold a `bstr` the callee may write
/// (`Equiv.BstrIn`), one of its own locals that holds `(bstr){0}`
/// (`Equiv.NullBstrIn`), as `mp_strip_ext` passes `&root` to `split_ext`.
/// After the call the local holds a view into the block of one of the
/// callee's `bstr` arguments, or still `(bstr){0}` (`Equiv.SlotOrNull`),
/// and the callee's proof takes the local apart as one that holds
/// `(bstr){0}` (`null_in_cases`); for another selection's theorem, its
/// own script does. None for another parameter, and for a theorem
/// without the fact or the step, or without a `bstr` argument.
fn at_local(h: &Summary, p: &str) -> Option<Summary> {
    let binder = format!("(h_{p} : Equiv.BstrIn m {p} ");
    let fact = format!("Equiv.BstrIn m' {p} ");
    let cases = format!("bstr_in_cases h_{p}");
    let takes = |t: &String| t.lines().any(|l| l.trim() == cases);
    let args = named(&h.binders, " : Equiv.IsBstr m ").join(", ");
    let script = Some(&h.tactic)
        .filter(|t| takes(t))
        .or_else(|| h.restated.as_ref().filter(|t| takes(t)))?;
    if !h.binders.contains(&binder) || args.is_empty() {
        return None;
    }
    let at = h.statement.find(&fact)?;
    let rest = &h.statement[at + fact.len()..];
    let slice = rest.split([' ', ')']).next().unwrap_or_default();
    let mut out = h.clone();
    out.binders = h
        .binders
        .replacen(&binder, &format!("(h_{p} : {NULL_IN} m {p} "), 1);
    out.statement = format!(
        "{}Equiv.SlotOrNull m' {p} {slice} [{args}]{}",
        &h.statement[..at],
        &rest[slice.len()..]
    );
    out.tactic = script
        .lines()
        .map(|l| {
            if l.trim() == cases {
                l.replacen("bstr_in_cases", "null_in_cases", 1)
            } else {
                l.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    out.restated = None;
    Some(out)
}

/// The callee's theorem `h` where its caller passes NULL for the pointer
/// parameter `p` that the theorem has hold a `bstr` the callee may write
/// (`Equiv.BstrIn`), as `split_ext`'s `root` is in `mp_get_ext`: a callee
/// proved for that may only write there where it is not NULL. `p` and the
/// facts about it go, its 16 bytes leave the callee's frame (`Unchanged`
/// where they were all it wrote), and the proof is the callee's without
/// the step that takes `p`'s fact apart. Where the callee fills `p`
/// whatever it holds (`Equiv.BstrSlot`, `bstrtoll`'s `rest`), the port
/// still makes the value the caller drops, and a leaf says that this
/// never fails (`null_rest_leaf`). None for another parameter.
pub(crate) fn at_null(h: &Summary, p: &str) -> Option<Summary> {
    if !writes(h, p) {
        return None;
    }
    let filled = h
        .binders
        .contains(&format!("(h_{p} : Equiv.BstrSlot m {p})"));
    let (head, rest) = h.statement.split_once("(fun r m' y => ")?;
    let end = closing(rest)?;
    let facts: Vec<String> = split_top(&rest[..end], " ∧ ")
        .into_iter()
        .filter_map(|f| without(f, p))
        .collect();
    let mut h = h.clone();
    h.binders = split_top(&h.binders, " ")
        .into_iter()
        .filter(|g| !mentions(g, p))
        .collect::<Vec<_>>()
        .join(" ");
    h.statement = format!(
        "{head}(fun r m' y => {}{}",
        facts.join(" ∧ "),
        replace_word(&rest[end..], p, "Achates.Ptr.null")
    );
    let cases = format!(" h_{p}");
    h.tactic = h
        .tactic
        .lines()
        .filter(|l| !l.ends_with(&cases))
        .collect::<Vec<_>>()
        .join("\n");
    if filled {
        h.tactic = h
            .tactic
            .replace("first | slot_leaf", "first | null_rest_leaf | slot_leaf");
        h.imports.push(REST_MODULE.0.to_owned());
    }
    Some(h)
}

/// The fact `f` of a statement whose callee is given NULL for `p`: the
/// frame without `p`'s 16 bytes, and no fact about `p`.
fn without(f: &str, p: &str) -> Option<String> {
    let Some(list) = f
        .strip_prefix("Equiv.UnchangedIn m m' [")
        .and_then(|l| l.strip_suffix(']'))
    else {
        return (!mentions(f, p)).then(|| f.to_owned());
    };
    let kept: Vec<&str> = split_top(list, ", ")
        .into_iter()
        .filter(|r| !mentions(r, p))
        .collect();
    Some(if kept.is_empty() {
        "Equiv.Unchanged m m'".to_owned()
    } else {
        format!("Equiv.UnchangedIn m m' [{}]", kept.join(", "))
    })
}

/// The index in `s` of the `)` that closes a parenthesis opened before it.
fn closing(s: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' if depth == 0 => return Some(i),
            ')' | ']' => depth -= 1,
            _ => {}
        }
    }
    None
}

/// `s` split at each `sep` outside parentheses and brackets.
fn split_top<'a>(s: &'a str, sep: &str) -> Vec<&'a str> {
    let mut out = Vec::new();
    let (mut depth, mut start) = (0usize, 0);
    let mut i = 0;
    while i < s.len() {
        let rest = &s[i..];
        if depth == 0 && rest.starts_with(sep) {
            out.push(&s[start..i]);
            i += sep.len();
            start = i;
            continue;
        }
        let ch = rest.chars().next().unwrap_or(' ');
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            _ => {}
        }
        i += ch.len_utf8();
    }
    out.push(&s[start..]);
    out.into_iter().filter(|g| !g.is_empty()).collect()
}

/// Whether `s` has the name `p` as a word of its own.
fn mentions(s: &str, p: &str) -> bool {
    s.match_indices(p).any(|(i, _)| alone(s, i, p.len()))
}

/// Whether the `len` bytes of `s` at `i` are a word of their own: no
/// letter, digit, `_`, `.` or `'` of a longer name touches them.
fn alone(s: &str, i: usize, len: usize) -> bool {
    let word = |c: char| c.is_alphanumeric() || matches!(c, '_' | '.' | '\'');
    !s[..i].chars().next_back().is_some_and(word) && !s[i + len..].chars().next().is_some_and(word)
}

/// `s` with each word `p` written `by`.
fn replace_word(s: &str, p: &str, by: &str) -> String {
    let mut out = String::new();
    let mut last = 0;
    for (i, _) in s.match_indices(p) {
        if alone(s, i, p.len()) {
            out.push_str(&s[last..i]);
            out.push_str(by);
            last = i + p.len();
        }
    }
    out.push_str(&s[last..]);
    out
}

/// Whether `script` states a callee's theorem with a view of the kinds
/// the module's steps take, or a callee function's theorem that assumes
/// the static objects (not a static object's fact, which the script
/// states at its own memory): it then imports it.
pub(crate) fn uses(script: &str) -> bool {
    script.contains("Equiv.SlotView m' ")
        || script.contains(&format!("{PAIR_VIEW} ∧ Equiv.SameBlock"))
        || script.lines().any(|l| {
            l.trim_start().starts_with("have h_")
                && l.contains(STATICS)
                && l.contains(" : Equiv.Equal ")
        })
}

/// The module, where `script` [`uses`] it, the module of a result that
/// may be `(bstr){0}` where the script states where one lies, the module
/// of a callee given a local that holds `(bstr){0}` where the script
/// states one, and the module of a loop callee's leaf stated with its
/// view's block where the script proves one so.
pub(crate) fn imports(script: &str, imports: &mut BTreeSet<String>) {
    if uses(script) {
        imports.insert(MODULE.0.to_owned());
    }
    if script.contains(OR_NULL_BLOCK) {
        imports.insert(NULL_MODULE.0.to_owned());
    }
    if script.contains(NULL_IN) {
        imports.insert(LOCAL_MODULE.0.to_owned());
    }
    if script.contains(VIEW_BLOCK_LEAF) {
        imports.insert(VIEW_BLOCK_MODULE.0.to_owned());
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    /// The statement `with_block` gives a theorem with the binders and
    /// the result relation given.
    fn statement(binders: &str, relation: &str) -> String {
        let text = format!(
            "theorem f (m : Achates.Mem) {binders} :\n    \
             Equiv.Equal (fun r m' y => {relation})\n      \
             (fun fuel => C) m\n      (R) := by\n  TACTIC\n"
        );
        Summary::of("f", &text, "prove_it".to_owned(), Vec::new(), "r")
            .map(|h| with_block(&h).statement)
            .unwrap_or_default()
    }

    #[test]
    fn a_callee_given_null_for_a_pointer_it_fills_leaves_the_memory_as_it_is() {
        let text = "theorem f (m : Achates.Mem) (a : Achates.Agg) (s_a : S) \
                    (h_a : Equiv.IsBstr m a s_a) (rest : Achates.Ptr) \
                    (h_rest : Equiv.BstrSlot m rest) :\n    \
                    Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(rest, 16)] ∧ \
                    y.1 = i64 r ∧ Equiv.BstrIn m' rest y.2)\n      \
                    (fun fuel => C fuel a rest) m\n      (R s_a) := by\n  TACTIC\n";
        let tactic = "slot_cases h_rest\nall_goals first | slot_leaf | skip";
        let h = Summary::of("f", text, tactic.to_owned(), Vec::new(), "R").expect("a theorem");
        let null = at_null(&h, "rest").expect("rest is a pointer it fills");
        assert!(!mentions(&null.binders, "rest"), "{}", null.binders);
        assert!(
            null.statement
                .contains("(fun r m' y => Equiv.Unchanged m m' ∧ y.1 = i64 r)"),
            "{}",
            null.statement
        );
        assert!(null.statement.contains("C fuel a Achates.Ptr.null"));
        assert_eq!(
            null.tactic,
            "all_goals first | null_rest_leaf | slot_leaf | skip"
        );
        assert_eq!(null.imports, [REST_MODULE.0]);
        assert!(at_null(&h, "a").is_none());
    }

    #[test]
    fn a_loop_callee_stated_with_its_views_block_proves_it_at_its_leaves() {
        let text = "theorem f (m : Achates.Mem) (a : Achates.Agg) (s_a : S) \
                    (h_a : Equiv.IsBstr m a s_a) :\n    \
                    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y)\n      \
                    (fun fuel => C) m\n      (R) := by\n  TACTIC\n";
        let tactic = |t: &str| {
            Summary::of("f", text, t.to_owned(), Vec::new(), "r").map(|h| with_block(&h).tactic)
        };
        let looped = tactic("loop_intro [F] (n)\nloop_run\nloop_rule (rf := g) [F]\nloop_run")
            .unwrap_or_default();
        assert!(looped.ends_with("\nloop_run\nall_goals view_block_leaf"));
        let mut modules = BTreeSet::new();
        imports(&looped, &mut modules);
        assert!(modules.contains(VIEW_BLOCK_MODULE.0));
        // A script of another tier proves the statement as it is.
        assert_eq!(
            tactic("equiv_tier2 [F]").as_deref(),
            Some("equiv_tier2 [F]")
        );
    }

    #[test]
    fn a_returned_bstr_names_the_block_of_a_bstr_or_else_a_c_string_argument() {
        let view = "Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y";
        let cstr = "(s : Achates.Ptr) (s_s : S) (h_s : Equiv.IsCStr m s s_s)";
        assert!(statement(cstr, view).contains("Equiv.IsBstr m' r y ∧ Equiv.PtrBlock [s] r)"));
        let both = format!("(a : Achates.Agg) (s_a : S) (h_a : Equiv.IsBstr m a s_a) {cstr}");
        assert!(statement(&both, view).contains("Equiv.IsBstr m' r y ∧ Equiv.SameBlock [a] r)"));
        let neither = statement("(c : Achates.I32)", view);
        assert!(neither.contains("Equiv.IsBstr m' r y)") && !neither.contains("Block"));
    }

    #[test]
    fn a_view_in_a_pair_and_a_bstr_left_in_a_slot_name_the_block_of_a_bstr_argument() {
        let binders = "(str : Achates.Agg) (s_str : S) (h_str : Equiv.IsBstr m str s_str) \
            (rest : Achates.Ptr) (h_rest : Equiv.BstrSlot m rest) (c : Achates.I8)";
        let s = statement(
            binders,
            "Equiv.UnchangedIn m m' [(rest, 16)] ∧ Equiv.IsBstr m' r y.1 ∧ Equiv.BstrIn m' rest y.2",
        );
        assert!(s.contains(
            "Equiv.IsBstr m' r y.1 ∧ Equiv.SameBlock [str] r ∧ \
             Equiv.BstrIn m' rest y.2 ∧ Equiv.SlotView m' rest [str])"
        ));
        assert!(uses(&s));
        // Two slots, each with its slice of a triple.
        let two = "(str : Achates.Agg) (s_str : S) (h_str : Equiv.IsBstr m str s_str) \
            (a : Achates.Ptr) (h_a : Equiv.BstrSlot m a) (b : Achates.Ptr) (h_b : Equiv.BstrSlot m b)";
        let s = statement(
            two,
            "Equiv.UnchangedIn m m' [(a, 16), (b, 16)] ∧ y.1 = r ∧ Equiv.BstrIn m' a y.2.1 ∧ \
             Equiv.BstrIn m' b y.2.2",
        );
        assert!(s.contains(
            "Equiv.BstrIn m' a y.2.1 ∧ Equiv.SlotView m' a [str] ∧ \
             Equiv.BstrIn m' b y.2.2 ∧ Equiv.SlotView m' b [str])"
        ));
        // A `bstr` given to read and write is not a slot: the template
        // says where its view goes (`Equiv.ViewStays`).
        let both = "(str : Achates.Agg) (s_str : S) (h_str : Equiv.IsBstr m str s_str) \
            (s : Achates.Ptr) (s_s : S) (h_s : Equiv.BstrIn m s s_s)";
        let s = statement(
            both,
            "Equiv.UnchangedIn m m' [(s, 16)] ∧ y.1 = r ∧ Equiv.BstrIn m' s y.2",
        );
        assert!(!s.contains("SlotView") && !uses(&s));
        // No `bstr` argument: nothing to name.
        let none = "(rest : Achates.Ptr) (h_rest : Equiv.BstrSlot m rest)";
        let s = statement(
            none,
            "Equiv.UnchangedIn m m' [(rest, 16)] ∧ Equiv.BstrIn m' rest y",
        );
        assert!(!s.contains("SlotView"));
    }

    #[test]
    fn a_bstr_left_in_a_slot_ends_where_the_one_bstr_argument_ends() {
        let ended = |binders: &str| {
            let text = format!(
                "theorem f (m : Achates.Mem) {binders} :\n    \
                 Equiv.Equal (fun r m' y => Equiv.BstrIn m' rest y.2)\n      \
                 (fun fuel => C) m\n      (R) := by\n  TACTIC\n"
            );
            Summary::of("f", &text, "prove_it".to_owned(), Vec::new(), "r")
                .map(|h| with_end(with_block(&h)).statement)
                .unwrap_or_default()
        };
        let one = "(str : Achates.Agg) (s_str : S) (h_str : Equiv.IsBstr m str s_str) \
                   (rest : Achates.Ptr) (h_rest : Equiv.BstrSlot m rest)";
        assert!(ended(one).contains(
            "Equiv.BstrIn m' rest y.2 ∧ Equiv.SlotView m' rest [str] ∧ \
             Equiv.SlotEnds m' rest str)"
        ));
        // Two arguments the view may be of: no one end.
        let two = format!("(a : Achates.Agg) (s_a : S) (h_a : Equiv.IsBstr m a s_a) {one}");
        let s = ended(&two);
        assert!(s.contains("Equiv.SlotView m' rest [a, str])") && !s.contains("SlotEnds"));
    }

    #[test]
    fn another_selections_theorem_stated_again_takes_its_script() {
        let text = |relation: &str| {
            format!(
                "theorem f (m : Achates.Mem) (a : Achates.Agg) (s_a : S) \
                 (h_a : Equiv.IsBstr m a s_a) :\n    \
                 Equiv.Equal (fun r m' y => {relation})\n      \
                 (fun fuel => C) m\n      (R) := by\n  TACTIC\n"
            )
        };
        let of = |relation: &str| {
            Summary::of(
                "f",
                &text(relation),
                "apply G.f".to_owned(),
                Vec::new(),
                "R",
            )
            .map(|mut h| {
                h.restated = Some("rw [e]\nscript".to_owned());
                with_block(&h).tactic
            })
        };
        // Where its view lies is a fact `G.f` does not state.
        assert_eq!(
            of("Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y").as_deref(),
            Some("rw [e]\nscript")
        );
        // No view: the statement is `G.f`'s.
        assert_eq!(
            of("Equiv.Unchanged m m' ∧ r = y").as_deref(),
            Some("apply G.f")
        );
    }

    /// `split_ext`'s theorem as its callers read it: `root` holds a `bstr`
    /// it may write, and its result may be `(bstr){0}`.
    fn split_ext() -> Summary {
        let text = "theorem split_ext (m : Achates.Mem) (path : Achates.Agg) (s_path : S) \
            (h_path : Equiv.IsBstr m path s_path) (root : Achates.Ptr) (s_root : S) \
            (h_root : Equiv.BstrIn m root s_root) (h_root_path : Equiv.OtherView root path) \
            (h_path_short : s_path.length < 2 ^ 31) :\n    \
            Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(root, 16)] ∧ \
            Equiv.IsBstrOrNull m' r y.1 ∧ Equiv.BstrIn m' root y.2)\n      \
            (fun fuel => C.split_ext fuel path root) m\n      \
            (R.split_ext s_path s_root) := by\n  TACTIC\n";
        let tactic = "bstr_cases h_path\nbstr_in_cases h_root\nev_run [C, R] 0".to_owned();
        Summary::of("split_ext", text, tactic, Vec::new(), "R.split_ext").unwrap()
    }

    #[test]
    fn a_callee_given_null_for_the_bstr_it_may_write_leaves_the_memory_unchanged() {
        let h = at_null(&split_ext(), "root").unwrap();
        // `root` and its facts go; the slice the Rust is given stays.
        assert_eq!(
            h.binders,
            "(m : Achates.Mem) (path : Achates.Agg) (s_path : S) \
             (h_path : Equiv.IsBstr m path s_path) (s_root : S) \
             (h_path_short : s_path.length < 2 ^ 31)"
        );
        assert_eq!(
            h.statement,
            "Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstrOrNull m' r y.1) \
             (fun fuel => C.split_ext fuel path Achates.Ptr.null) m \
             (R.split_ext s_path s_root)"
        );
        assert_eq!(h.tactic, "bstr_cases h_path\nev_run [C, R] 0");
        // Where the result lies, which may be NULL.
        assert!(
            with_block(&h)
                .statement
                .contains("Equiv.IsBstrOrNull m' r y.1 ∧ Equiv.SameBlockOrNull [path] r)")
        );
        let mut imports = BTreeSet::new();
        super::imports(&with_block(&h).statement, &mut imports);
        assert!(imports.contains(NULL_MODULE.0));
        // `path` is not a `bstr` it may write.
        assert!(at_null(&split_ext(), "path").is_none());
        // A frame of two slots keeps the other.
        let mut two = split_ext();
        two.statement = two
            .statement
            .replace("[(root, 16)]", "[(root, 16), (rest, 16)]");
        let h = at_null(&two, "root").unwrap();
        assert!(
            h.statement
                .contains("y => Equiv.UnchangedIn m m' [(rest, 16)] ∧ Equiv.IsBstrOrNull")
        );
    }

    #[test]
    fn a_callee_is_stated_at_null_only_where_every_call_passes_null() {
        let def = |name: &str, params: &[&str], body: &str| Def {
            name: name.to_owned(),
            params: params
                .iter()
                .map(|p| ((*p).to_owned(), "T".to_owned()))
                .collect(),
            ret: "M Agg".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        };
        let null = "    let t2 : Agg ← M.P.split_ext fuel t1 Ptr.null\n";
        let slot = "    let t3 : Agg ← M.P.split_ext fuel t2 out\n";
        let defs: BTreeMap<String, Def> = [
            def("M.P.split_ext", &["fuel", "path", "root"], ""),
            def("M.P.get", &["fuel", "path"], null),
            def("M.P.strip", &["fuel", "path", "out"], slot),
            def(
                "M.P.both",
                &["fuel", "path", "out"],
                &format!("{null}{slot}"),
            ),
        ]
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect();
        let at = |caller: &str| {
            at_calls(split_ext(), &defs[caller], "M.P.split_ext", &defs)
                .unwrap()
                .statement
        };
        assert!(at("M.P.get").contains("split_ext fuel path Achates.Ptr.null"));
        assert_eq!(at("M.P.strip"), split_ext().statement);
        assert_eq!(at("M.P.both"), split_ext().statement);
        // A caller that does not call it.
        assert_eq!(
            at_calls(split_ext(), &defs["M.P.get"], "M.P.other", &defs)
                .unwrap()
                .statement,
            split_ext().statement
        );
    }

    #[test]
    fn a_callee_is_no_step_where_a_call_passes_a_local_left_undefined_for_the_bstr_it_may_write() {
        let def = |name: &str, params: &[&str], body: &str| Def {
            name: name.to_owned(),
            params: params
                .iter()
                .map(|p| ((*p).to_owned(), "T".to_owned()))
                .collect(),
            ret: "M Agg".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        };
        let strip = "  let path_p ← Mem.alloca 16 8\n  let root_1 ← Mem.alloca 16 8\n  \
                     let t3 : Agg ← M.P.split_ext fuel t2 root_1\n";
        let copy = "  let mut path_p : Ptr ← Mem.alloca 16 8\n  \
                    let t3 : Agg ← M.P.split_ext fuel t2 path_p\n";
        let defs: BTreeMap<String, Def> = [
            def("M.P.split_ext", &["fuel", "path", "root"], ""),
            def("M.P.strip", &["fuel", "path"], strip),
            def("M.P.copy", &["fuel", "path"], copy),
        ]
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect();
        assert_eq!(
            own_locals(&defs["M.P.strip"]),
            BTreeSet::from(["root_1".to_owned()])
        );
        assert!(own_locals(&defs["M.P.copy"]).is_empty());
        // `root_1` is the caller's own local: no step takes the call.
        assert!(at_calls(split_ext(), &defs["M.P.strip"], "M.P.split_ext", &defs).is_none());
        // A parameter's copy holds the parameter's view.
        assert!(at_calls(split_ext(), &defs["M.P.copy"], "M.P.split_ext", &defs).is_some());
        // A parameter the callee only reads may be a local.
        let read = Summary {
            binders: split_ext().binders.replace(
                "(h_root : Equiv.BstrIn m root s_root)",
                "(h_root : Equiv.IsCStr m root s_root)",
            ),
            ..split_ext()
        };
        assert!(at_calls(read, &defs["M.P.strip"], "M.P.split_ext", &defs).is_some());
        // 16 bytes the callee fills whatever they hold may be a local.
        let slot = Summary {
            binders: split_ext().binders.replace(
                "(h_root : Equiv.BstrIn m root s_root)",
                "(h_root : Equiv.BstrSlot m root)",
            ),
            ..split_ext()
        };
        let h = at_calls(slot.clone(), &defs["M.P.strip"], "M.P.split_ext", &defs).unwrap();
        assert_eq!(h.statement, slot.statement);
        assert_eq!(h.imports, [LOCAL_MODULE.0]);
    }

    #[test]
    fn a_callee_called_through_a_binder_with_a_local_for_its_slot_imports_the_local_s_steps() {
        let def = |name: &str, params: &[&str], body: &str| Def {
            name: name.to_owned(),
            params: params
                .iter()
                .map(|p| ((*p).to_owned(), "T".to_owned()))
                .collect(),
            ret: "M Agg".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        };
        // `stream/`'s `mp_split_proto` hands `misc/`'s `bstr_split_tok` its
        // local `r_1`, which it never set, through `Ext.bstr_split_tok`.
        let body = "  let path_p ← Mem.alloca 16 8\n  let r_1 ← Mem.alloca 16 8\n  \
                    let t10 : Bool ← Ext.split_ext.call t6 r_1\n";
        let proto = def("S.P.mp_split_proto", &["fuel", "path", "out_url"], body);
        let ext = def("M.P.split_ext", &["fuel", "path", "root"], "");
        let slot = Summary {
            binders: split_ext().binders.replace(
                "(h_root : Equiv.BstrIn m root s_root)",
                "(h_root : Equiv.BstrSlot m root)",
            ),
            ..split_ext()
        };
        let h = at_linked_calls(slot.clone(), &proto, &ext).unwrap();
        assert_eq!(h.statement, slot.statement);
        assert_eq!(h.imports, [LOCAL_MODULE.0]);
        // A `bstr` the callee may read first, in a local: no step takes it.
        assert!(at_linked_calls(split_ext(), &proto, &ext).is_none());
        // A caller that makes no such call keeps the theorem as it is.
        let other = def(
            "S.P.other",
            &["fuel", "path"],
            "  let r_1 ← Mem.alloca 16 8\n",
        );
        let h = at_linked_calls(slot, &other, &ext).unwrap();
        assert!(h.imports.is_empty());
    }

    #[test]
    fn a_callee_given_a_local_that_holds_an_empty_bstr_leaves_a_view_or_the_empty_bstr_there() {
        let def = |name: &str, params: &[&str], body: &str| Def {
            name: name.to_owned(),
            params: params
                .iter()
                .map(|p| ((*p).to_owned(), "T".to_owned()))
                .collect(),
            ret: "M Agg".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        };
        let zero = "  let root_1 ← Mem.alloca 16 8\n  Mem.store root_1 Ptr.null\n  \
                    let t1 : Ptr ← Ptr.add root_1 1 8\n  Mem.zero t1 8\n";
        let call = "  let t3 : Agg ← M.P.split_ext fuel t2 root_1\n";
        // Only the pointer set: the length is left undefined.
        let half = "  let root_1 ← Mem.alloca 16 8\n  Mem.store root_1 Ptr.null\n";
        let defs: BTreeMap<String, Def> = [
            def("M.P.split_ext", &["fuel", "path", "root"], ""),
            def("M.P.strip", &["fuel", "path"], &format!("{zero}{call}")),
            def("M.P.half", &["fuel", "path"], &format!("{half}{call}")),
        ]
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect();
        let h = at_calls(split_ext(), &defs["M.P.strip"], "M.P.split_ext", &defs).unwrap();
        assert_eq!(
            h.binders,
            split_ext().binders.replace(
                "(h_root : Equiv.BstrIn m root s_root)",
                "(h_root : Equiv.NullBstrIn m root s_root)"
            )
        );
        assert_eq!(
            h.statement,
            split_ext().statement.replace(
                "Equiv.BstrIn m' root y.2)",
                "Equiv.SlotOrNull m' root y.2 [path])"
            )
        );
        assert_eq!(
            h.tactic,
            "bstr_cases h_path\nnull_in_cases h_root\nev_run [C, R] 0"
        );
        let mut imports = BTreeSet::new();
        super::imports(&h.have(&[]), &mut imports);
        assert!(imports.contains(LOCAL_MODULE.0));
        assert!(at_calls(split_ext(), &defs["M.P.half"], "M.P.split_ext", &defs).is_none());
        // A proof that does not take the local apart.
        let mut other = split_ext();
        other.tactic = "ev_run [C, R] 0".to_owned();
        assert!(at_calls(other.clone(), &defs["M.P.strip"], "M.P.split_ext", &defs).is_none());
        // Another selection's theorem: its own script does.
        other.tactic = "apply G.split_ext <;> assumption".to_owned();
        other.restated = Some(format!("rw [e]\n{}", split_ext().tactic));
        let h = at_calls(other, &defs["M.P.strip"], "M.P.split_ext", &defs).unwrap();
        assert_eq!(
            h.tactic,
            "rw [e]\nbstr_cases h_path\nnull_in_cases h_root\nev_run [C, R] 0"
        );
        assert!(h.restated.is_none());
    }

    #[test]
    fn the_module_is_imported_where_a_script_states_such_a_view() {
        let mut imports = BTreeSet::new();
        super::imports(
            "have h_f (m : Achates.Mem) : Equiv.IsBstr m' r y ∧ X := by",
            &mut imports,
        );
        assert!(imports.is_empty());
        super::imports(
            "have h_f : Equiv.BstrIn m' rest y.2 ∧ Equiv.SlotView m' rest [s])",
            &mut imports,
        );
        assert!(imports.contains(MODULE.0));
        // A callee that assumes the static objects, not the caller, nor a
        // static object's fact.
        assert!(uses(
            "have h_f (m : M) (h_statics : Equiv.StaticsReady I m) : Equiv.Equal P C m R := by"
        ));
        assert!(!uses(
            "have h_g (m : M) (h_statics : Equiv.StaticsReady I m) : Equiv.StrTable m G 3 r := by"
        ));
        assert!(!uses(
            "static_strings [S, r]\nh_statics : Equiv.StaticsReady I m"
        ));
    }
}
