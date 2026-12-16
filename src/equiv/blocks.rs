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
//! callee that reads the static objects their facts at the call.

use std::collections::BTreeSet;

use crate::equiv::calls::Summary;

/// The module of the steps for a view in a pair or in 16 bytes a callee
/// wrote, and for a caller that pops its locals after the call; and its
/// file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.SlotView", "Equiv/SlotView.lean");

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

/// Whether `script` states a callee's theorem with a view of the kinds
/// the module's steps take: it then imports it.
pub(crate) fn uses(script: &str) -> bool {
    script.contains("Equiv.SlotView m' ")
        || script.contains(&format!("{PAIR_VIEW} ∧ Equiv.SameBlock"))
        || script
            .lines()
            .any(|l| l.trim_start().starts_with("have h_") && l.contains(STATICS))
}

/// The module, where `script` [`uses`] it.
pub(crate) fn imports(script: &str, imports: &mut BTreeSet<String>) {
    if uses(script) {
        imports.insert(MODULE.0.to_owned());
    }
}

#[cfg(test)]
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
        // A callee that assumes the static objects, not the caller.
        assert!(uses(
            "have h_f (m : M) (h_statics : Equiv.StaticsReady I m) : P := by"
        ));
        assert!(!uses(
            "static_strings [S, r]\nh_statics : Equiv.StaticsReady I m"
        ));
    }
}
