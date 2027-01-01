//! What the generator makes once and uses again: a function's goal is asked
//! for by the search, by each caller that states its theorem, and by each
//! caller's caller.

use std::collections::BTreeMap;

use serde_json::Value;

use super::Sides;
use crate::equiv::Row;
use crate::equiv::calls::Summary;
use crate::equiv::prove::Goal;
use crate::equiv::search::Reach;

/// The row of a function, and its goal if a template applies.
pub(super) type Pair = (Row, Option<(Goal, Reach)>);

/// The goals and the callees' theorems made so far. Both depend on whether
/// a goal is made for its caller's script (`Sides::in_callee`), the last
/// part of each key.
#[derive(Default)]
pub(super) struct Made {
    /// The pairs [`Sides::pair`] gives, by the function's Lean name.
    pairs: BTreeMap<(String, bool), Pair>,
    /// The theorems [`Sides::imported_steps`] gives, by the function's Lean
    /// name and whether the caller takes the layout's answers.
    pub(super) steps: BTreeMap<(String, bool, bool), Vec<Summary>>,
}

impl Sides {
    /// The row of one `status.json` entry, and its goal if a template applies.
    pub(in crate::equiv) fn pair(&self, e: &Value) -> Pair {
        let lean = e.get("lean").and_then(Value::as_str).unwrap_or("");
        if lean.is_empty() {
            return self.new_pair(e);
        }
        let key = (lean.to_owned(), self.in_callee.get());
        if let Some(pair) = self.made.borrow().pairs.get(&key) {
            return pair.clone();
        }
        let pair = self.new_pair(e);
        self.made.borrow_mut().pairs.insert(key, pair.clone());
        pair
    }

    /// Forgets the pair of the function `lean`.
    #[cfg(test)]
    pub(in crate::equiv) fn forget(&self, lean: &str) {
        self.made.borrow_mut().pairs.retain(|(n, _), _| n != lean);
    }
}
