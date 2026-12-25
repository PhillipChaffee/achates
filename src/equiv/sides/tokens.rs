//! A word the bridge's imports reserve, as a name in a statement.
//!
//! Aeneas's library declares syntax with the word `name` in it
//! (`step_array_spec (name := ..) ..`), so Lean reads `name` as a token of
//! its own in every file that imports that library: a binder called `name`
//! does not parse. A C parameter may be called that
//! (`mp_guess_lang_from_filename (bstr name, ..)`), and a statement names
//! each argument after its parameter. Such a statement writes the word
//! between `«` and `»`, which Lean reads as an identifier whatever the
//! word is. The names made from it (`s_name`, `h_name`) are words of their
//! own and stay.

use super::super::prove::Goal;

/// The words: each is a token where the statements are read.
const RESERVED: [&str; 1] = ["name"];

/// `goal` with each reserved word that one of its binders has quoted,
/// wherever the word stands as a name of its own, in the statement and in
/// each script.
pub(super) fn quoted(mut goal: Goal) -> Goal {
    for word in RESERVED {
        if !goal.text.contains(&format!("({word} : ")) {
            continue;
        }
        goal.text = quote(&goal.text, word);
        let parts = [
            &mut goal.script,
            &mut goal.transport,
            &mut goal.prelude,
            &mut goal.aux,
        ];
        for text in parts.into_iter().flatten() {
            *text = quote(text, word);
        }
    }
    goal
}

/// `text` with `word` quoted where it is an identifier of its own: no part
/// of a longer one, no field after a dot, and not in a string or between
/// backquotes.
fn quote(text: &str, word: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(word) {
        let (before, tail) = rest.split_at(at);
        let after = tail.strip_prefix(word).unwrap_or(tail);
        out.push_str(before);
        let joined =
            out.chars().next_back().is_some_and(joins_before) || after.starts_with(joins_after);
        if joined {
            out.push_str(word);
        } else {
            out.push('«');
            out.push_str(word);
            out.push('»');
        }
        rest = after;
    }
    out.push_str(rest);
    out
}

/// Whether a word after `c` is part of what `c` ends, or is no name.
fn joins_before(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '.' | '«' | '"' | '\'' | '`')
}

/// Whether a word before `c` goes on with it, or is no name.
fn joins_after(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '»' | '"' | '!' | '?' | '`')
}

#[cfg(test)]
mod tests {
    use super::super::super::prove::Goal;
    use super::{quote, quoted};

    fn goal(text: &str, script: Option<&str>) -> Goal {
        Goal {
            name: "f".into(),
            text: text.into(),
            unfold: Vec::new(),
            sources: String::new(),
            script: script.map(str::to_owned),
            transport: None,
            imports: Vec::new(),
            prelude: None,
            aux: None,
        }
    }

    #[test]
    fn a_binder_called_name_is_quoted_and_the_names_made_from_it_stay() {
        let g = quoted(goal(
            "theorem f (name : Achates.Agg) (s_name : S) (h_name : Equiv.IsBstr m name s_name) :\n    \
             Equiv.Equal R (fun fuel => C.f fuel name lang) m (r.f s_name) := by\n  TACTIC\n",
            Some("run [C.f, name_v]\nexact h_name.trans (x.name) name"),
        ));
        assert_eq!(
            g.text,
            "theorem f («name» : Achates.Agg) (s_name : S) (h_name : Equiv.IsBstr m «name» s_name) :\n    \
             Equiv.Equal R (fun fuel => C.f fuel «name» lang) m (r.f s_name) := by\n  TACTIC\n"
        );
        assert_eq!(
            g.script.as_deref(),
            Some("run [C.f, name_v]\nexact h_name.trans (x.name) «name»")
        );
    }

    #[test]
    fn a_statement_with_no_such_binder_is_left_as_it_is() {
        let text = "theorem f (s : S) (h : P s) : Q (rename s) name := by\n  TACTIC\n";
        let g = quoted(goal(text, Some("exact name")));
        assert_eq!(g.text, text);
        assert_eq!(g.script.as_deref(), Some("exact name"));
    }

    #[test]
    fn a_word_in_a_string_or_a_longer_name_is_no_name_of_its_own() {
        assert_eq!(
            quote("Ptr.fn \"name\" `name names name' a.name (name)", "name"),
            "Ptr.fn \"name\" `name names name' a.name («name»)"
        );
        assert_eq!(quote("name", "name"), "«name»");
        assert_eq!(quote("", "name"), "");
    }
}
