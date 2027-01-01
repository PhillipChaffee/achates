//! A callee's theorem as a contract (`links::Stated`), stated once as a
//! definition in a module of its own (`<Lib>.Stated.<theorem>`), where the
//! theorem has the binder `(contract_.. : <theorem>.contract_.. H inst)`.
//!
//! `stream_slice.c`'s `open2` takes 18 such contracts, each a callee's
//! whole statement; written out as binders, Lean did not elaborate the
//! statement in 3 GB. The module imports what the theorem does, so the
//! definitions mean what the binders meant; every tier's tactic starts by
//! unfolding them where the theorem has them (`unfold`), so its steps see
//! the statements as before.

use std::fmt::Write as _;

/// The theorem `thm` of `text` with its stated contracts as definitions:
/// the text with each such binder replaced, the definitions (each with
/// its doc line), and the tactic lines that unfold them. None where the
/// theorem has no stated contract.
pub(crate) fn split(thm: &str, text: &str) -> Option<(String, String, String)> {
    let head = format!("theorem {thm} ");
    let line = text.lines().find(|l| l.starts_with(&head))?;
    let binders_text = line.strip_prefix(&head)?.strip_suffix(" :")?;
    let binders = top_level(binders_text)?;
    let world: Vec<(&str, &str)> = binders
        .iter()
        .filter_map(|b| {
            let inner = b.strip_prefix('(')?.strip_suffix(')')?;
            let (name, _) = inner.split_once(" : ")?;
            matches!(name, "H" | "inst").then_some((name, b.as_str()))
        })
        .collect();
    let mut defs = String::new();
    let mut unfolds = String::new();
    let mut out: Vec<String> = Vec::new();
    for (i, b) in binders.iter().enumerate() {
        let Some((h, prop)) = stated(b) else {
            out.push(b.clone());
            continue;
        };
        let class = i
            .checked_sub(1)
            .and_then(|j| binders.get(j))
            .and_then(|c| c.strip_prefix('[')?.strip_suffix(']'))
            .filter(|c| prop.contains(&format!("{c}.call")))?;
        let used: Vec<(&str, &str)> = world
            .iter()
            .filter(|(n, _)| mentions(prop, n) || (*n == "H" && mentions(prop, "inst")))
            .copied()
            .collect();
        let params: Vec<&str> = used.iter().map(|(_, b)| *b).collect();
        let args: Vec<&str> = used.iter().map(|(n, _)| *n).collect();
        let def = format!("{thm}.{h}");
        let _ = writeln!(
            defs,
            "/-- The hypothesis `{h}` of `{thm}`. -/\ndef {def} {}[{class}] : Prop :=\n  {prop}\n",
            params.iter().fold(String::new(), |s, p| s + p + " ")
        );
        let _ = writeln!(unfolds, "unfold {def} at {h}");
        let args = args.iter().fold(String::new(), |s, a| s + " " + a);
        out.push(format!("({h} : {def}{args})"));
    }
    if defs.is_empty() {
        return None;
    }
    let new_line = format!("{head}{} :", out.join(" "));
    let text = text.replacen(line, &new_line, 1);
    Some((text, defs, unfolds.trim_end().to_owned()))
}

/// A stated contract's binder `(contract_.. : ∀ .., Equiv.Equal ..)`: its
/// name and its proposition.
fn stated(b: &str) -> Option<(&str, &str)> {
    let inner = b.strip_prefix('(')?.strip_suffix(')')?;
    let (h, prop) = inner.split_once(" : ")?;
    (h.starts_with("contract_") && prop.starts_with("∀ ") && prop.contains("Equiv.Equal "))
        .then_some((h, prop))
}

/// Whether `text` has the word `w`.
fn mentions(text: &str, w: &str) -> bool {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.' || c == '\''))
        .any(|t| t == w || t.starts_with(&format!("{w}.")))
}

/// The binders of a theorem, `(..)`, `[..]` or `{..}`, at the top level of
/// `text`; a `«..»` name may hold brackets.
fn top_level(text: &str) -> Option<Vec<String>> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut quoted = false;
    let mut cur = String::new();
    for ch in text.chars() {
        match ch {
            '«' => quoted = true,
            '»' => quoted = false,
            '(' | '[' | '{' if !quoted => depth += 1,
            ')' | ']' | '}' if !quoted => depth = depth.checked_sub(1)?,
            ' ' if depth == 0 && !quoted => {
                if !cur.is_empty() {
                    out.push(std::mem::take(&mut cur));
                }
                continue;
            }
            _ => {}
        }
        cur.push(ch);
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    (depth == 0).then_some(out)
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    const STATED: &str = "(contract_S_get_size : ∀ (h : H) (m : Achates.Mem) (s : Achates.Ptr), \
        Equiv.Equal (fun r m' y => R) (fun _ => S.Ext.S_get_size.call s) m (k.get_size inst h s))";

    fn theorem(binders: &str) -> String {
        format!(
            "/-- doc -/\ntheorem f (H : Type) (inst : k.host.Host H) (h : H) {binders} :\n    \
             Equiv.Equal R\n      (fun fuel => C) m\n      (r) := by\n  TACTIC\n"
        )
    }

    #[test]
    fn a_stated_contract_becomes_a_definition_the_binder_names() {
        let text = theorem(&format!(
            "(m : Achates.Mem) [S.Ext.S_get_size] {STATED} [S.Ext.«int(*)(struct_stream*)»] \
             (contract_fstat : Equiv.Host.fstat S.Ext.fstat.call inst.fstat)"
        ));
        let (out, defs, unfolds) = split("f", &text).expect("a stated contract");
        assert!(out.contains(
            "[S.Ext.S_get_size] (contract_S_get_size : f.contract_S_get_size H inst) \
             [S.Ext.«int(*)(struct_stream*)»]"
        ));
        // The contract with the world, and the others, stay as they were.
        assert!(out.contains("(contract_fstat : Equiv.Host.fstat S.Ext.fstat.call inst.fstat)"));
        assert!(out.ends_with(":= by\n  TACTIC\n"));
        assert!(defs.starts_with(
            "/-- The hypothesis `contract_S_get_size` of `f`. -/\ndef f.contract_S_get_size \
             (H : Type) (inst : k.host.Host H) [S.Ext.S_get_size] : Prop :=\n  ∀ (h : H)"
        ));
        assert_eq!(
            unfolds,
            "unfold f.contract_S_get_size at contract_S_get_size"
        );
    }

    #[test]
    fn a_contract_without_the_world_takes_none_of_it() {
        let stated = "(contract_g : ∀ (m : Achates.Mem), Equiv.Equal (fun r m' y => R) \
                      (fun _ => S.Ext.g.call) m (k.g))";
        let text = theorem(&format!("[S.Ext.g] {stated}"));
        let (out, defs, _) = split("f", &text).expect("a stated contract");
        assert!(out.contains("(contract_g : f.contract_g)"));
        assert!(defs.contains("def f.contract_g [S.Ext.g] : Prop :="));
    }

    #[test]
    fn a_theorem_without_stated_contracts_is_left_alone() {
        let text = theorem("(contract_fstat : Equiv.Host.fstat S.Ext.fstat.call inst.fstat)");
        assert!(split("f", &text).is_none());
        // A contract whose class does not precede it is not taken apart.
        let text = theorem(&format!("[S.Ext.other] {STATED}"));
        assert!(split("f", &text).is_none());
    }

    #[test]
    fn only_a_contract_for_every_call_is_a_stated_one() {
        let prop = "∀ (a : Nat), Equiv.Equal (f a)";
        assert_eq!(
            stated(&format!("(contract_f : {prop})")),
            Some(("contract_f", prop))
        );
        for b in [
            format!("(h_f : {prop})"),
            "(contract_f : Equiv.Equal f)".to_owned(),
            "(contract_f : ∀ (a : Nat), Known a)".to_owned(),
            format!("contract_f : {prop}"),
        ] {
            assert_eq!(stated(&b), None, "{b}");
        }
    }

    #[test]
    fn only_a_contract_spelled_out_in_the_binder_is_stated() {
        assert!(stated(STATED).is_some());
        for (from, to) in [
            ("(contract_", "(h_"),
            (": ∀ (h : H)", ": Π (h : H)"),
            ("Equiv.Equal ", "Equiv.Same "),
        ] {
            let other = STATED.replace(from, to);
            assert_ne!(other, STATED);
            assert!(stated(&other).is_none(), "{other}");
        }
    }
}
