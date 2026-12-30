//! The script of a function without a loop that joins strings with
//! `ta_asprintf` (`mp_path_join_bstr`: `"%.*s%s%.*s"`), against a port that
//! builds the same bytes in a vector: tier 3's symbolic execution, with the
//! steps of `Equiv/Asprintf.lean`, which every theorem that takes the
//! contract imports.
//!
//! The port has none of the literals the C side passes (the format, `""`
//! and `"/"`), so the script states the bytes of each, from the statement's
//! hypothesis on the static objects. It also states the fact of each
//! character table the C side reads that the port has as a slice constant,
//! which tier 3's own tactic would look for inside the theorem: every such
//! proof is a theorem of its own, since two of them in one theorem pass
//! 3 GB.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::{Scripted, Sides, short_name};
use crate::equiv::lean::{self, Def};
use crate::equiv::links::Linked;
use crate::equiv::search::{CLoop, Reach};

/// The definition of the contract.
const CONTRACT: &str = "Equiv.Contract.taAsprintf";

/// How the C side calls it.
const CALL: &str = "Ext.ta_asprintf.call ";

/// How `Statics.init` makes a string literal: its block, its bytes without
/// the last NUL, and its size.
const LITERAL: &str = "Mem.allocString ";

/// The port's copy of `strndup`, which `Equiv.strndup_ok` takes whole.
const STRNDUP: &str = ".clib.strndup";

/// A string literal of the C side: the definition of its pointer, and its
/// bytes.
pub(super) type Literal = (String, Vec<u8>);

impl Sides {
    /// The script, where the C side calls `ta_asprintf` itself, takes no
    /// other contract and has no loop.
    pub(super) fn asprintf_script(
        &self,
        c_def: &Def,
        rust: &str,
        linked: &Linked,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        let alone = matches!(linked.libc.as_slice(), [(_, contract)] if contract == CONTRACT);
        let other = linked.stated || !linked.host.is_empty() || !linked.emitted.is_empty();
        if !alone || other || !c_def.body.contains(CALL) || !reach.axioms.is_empty() {
            return None;
        }
        let reached = lean::reach(&self.c_defs, &c_def.name, &[]);
        let loops = |n: &String| {
            let d = self.c_defs.get(n);
            d.is_some_and(|d| d.body.contains("Fuel.mk"))
        };
        if reached.iter().any(loops) {
            return None;
        }
        let tables: Vec<(String, String)> = self
            .globals(c_def, rust)
            .ok()?
            .into_iter()
            .filter(|g| g.fact == format!("Equiv.IsCStr m {} {}", g.c, g.rust))
            .map(|g| (g.c, g.rust))
            .collect();
        let mut s = Scripted::of(script(&literals(&self.c_defs, c_def), &tables), &[]);
        let strndup = self.r_defs.keys().filter(|n| n.ends_with(STRNDUP));
        s.folded.extend(strndup.cloned());
        s.folded.extend(tables.into_iter().map(|(_, r)| r));
        reach.c_loop = CLoop::Template;
        Some(s)
    }
}

/// The string literals the C function names, in the order of their names.
pub(super) fn literals(c_defs: &BTreeMap<String, Def>, c_def: &Def) -> Vec<Literal> {
    let named = lean::named_in(c_defs, &c_def.name, &c_def.body);
    let bytes: BTreeMap<u64, Vec<u8>> = c_defs
        .iter()
        .filter(|(n, _)| n.contains(".Statics."))
        .flat_map(|(_, d)| d.body.lines())
        .filter_map(literal)
        .collect();
    named
        .into_iter()
        .filter_map(|n| {
            let block = short_name(&n).strip_prefix("str_")?.parse().ok()?;
            Some((n, bytes.get(&block)?.clone()))
        })
        .collect()
}

/// The block and the bytes of the literal that a line of `Statics.init`
/// makes (`Mem.allocString 138 [47] 2`), where the bytes are all of it.
fn literal(line: &str) -> Option<(u64, Vec<u8>)> {
    let rest = line.trim().strip_prefix(LITERAL)?;
    let (block, rest) = rest.split_once(" [")?;
    let (bytes, size) = rest.split_once("] ")?;
    let bytes: Vec<u8> = bytes
        .split(", ")
        .filter(|b| !b.is_empty())
        .map(|b| b.parse().ok())
        .collect::<Option<_>>()?;
    let whole = size.trim().parse() == Ok(bytes.len() + 1);
    (whole && !bytes.contains(&0)).then_some((block.parse().ok()?, bytes))
}

/// The script: the bytes of each literal, the fact of each character table
/// (`tables`: the C object and the port's slice constant, which stays
/// folded), then tier 3's run with the module's steps. Each fact is stated
/// for every memory that holds the static objects, on one line, so that
/// its proof becomes a theorem of its own (`prove::hoist`).
fn script(literals: &[Literal], tables: &[(String, String)]) -> String {
    let mut s = String::new();
    let init = |name: &str| name.rsplit_once('.').map_or("", |(s, _)| s).to_owned();
    for (k, (name, bytes)) in literals.iter().enumerate() {
        let list: Vec<String> = bytes.iter().map(|b| format!("{b}#u8")).collect();
        let _ = write!(
            s,
            "have h_literal_{k} (m : Achates.Mem) (h_statics : Equiv.StaticsReady {}.init m) : \
             Equiv.Region m {name} (([{}] : List Aeneas.Std.U8) ++ [⟨0⟩]) := by\n  \
             static_region h_statics\nspecialize h_literal_{k} m h_statics\n\
             unfold {name} at h_literal_{k}\n",
            init(name),
            list.join(", ")
        );
    }
    for (k, (c, rust)) in tables.iter().enumerate() {
        let _ = write!(
            s,
            "have h_static_{k} (m : Achates.Mem) (h_statics : Equiv.StaticsReady {}.init m) : \
             Equiv.IsCStr m {c} {rust} := by\n  static_region h_statics\n\
             specialize h_static_{k} m h_statics\n\
             simp only [Equiv.IsCStr, {c}] at h_static_{k}\n",
            init(c),
        );
    }
    s.push_str("loop_cases\nloop_intro [UNFOLD, Equiv.miscCopy] 0\nloop_run");
    s
}

#[cfg(test)]
#[expect(
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    #[test]
    fn a_literal_of_the_statics() {
        let line = "  Mem.allocString 137 [37, 46, 42, 115] 5";
        assert_eq!(literal(line), Some((137, b"%.*s".to_vec())));
        assert_eq!(literal("  Mem.allocString 97 [] 1"), Some((97, vec![])));
        // Bytes left out at the end, or a NUL in the middle, are no C
        // string of just these bytes.
        assert_eq!(literal("  Mem.allocString 9 [47] 3"), None);
        assert_eq!(literal("  Mem.allocString 9 [47, 0, 48] 4"), None);
        assert_eq!(literal("  Mem.zero Statics.g_x 2"), None);
    }

    #[test]
    fn the_literals_a_function_names() {
        let defs: BTreeMap<String, Def> = lean::parse(
            "namespace M.Statics\n\ndef str_7 : Ptr := .obj 7 0\n\n\
             def str_8 : Ptr := .obj 8 0\n\ndef g_seps : Ptr := .obj 9 0\n\n\
             def init : M Unit := do\n  Mem.allocString 7 [37, 115] 3\n  \
             Mem.allocString 8 [47] 2\n  Mem.zero g_seps 2\n\nend M.Statics\n\n\
             namespace M.F_c\n\ndef f [Ext.ta_asprintf] (fuel : Nat) (p : Ptr) : M Ptr := do\n  \
             let t1 : Ptr ← Ext.ta_asprintf.call p Statics.str_7 [(VArg.ptr \"char\" p)]\n  \
             let t2 : Ptr ← Libc.strchr Statics.g_seps (0 : I32)\n  return t1\n\nend M.F_c\n",
        )
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect();
        let got = literals(&defs, &defs["M.F_c.f"]);
        assert_eq!(got, [("M.Statics.str_7".to_owned(), b"%s".to_vec())]);
    }

    #[test]
    fn the_script_states_each_literal() {
        let s = script(
            &[
                ("M.Statics.str_7".to_owned(), b"%s".to_vec()),
                ("M.Statics.str_8".to_owned(), vec![]),
            ],
            &[("M.Statics.g_seps".to_owned(), "r.SEPS".to_owned())],
        );
        assert!(s.starts_with(
            "have h_literal_0 (m : Achates.Mem) (h_statics : Equiv.StaticsReady M.Statics.init m) \
             : Equiv.Region m M.Statics.str_7 (([37#u8, 115#u8] : List Aeneas.Std.U8) ++ [⟨0⟩]) \
             := by\n  static_region h_statics\nspecialize h_literal_0 m h_statics\n\
             unfold M.Statics.str_7 at h_literal_0\n"
        ));
        assert!(s.contains(") : Equiv.Region m M.Statics.str_8 (([] : "));
        // The table's fact, with the port's constant folded in it.
        assert!(s.contains(
            "have h_static_0 (m : Achates.Mem) (h_statics : Equiv.StaticsReady M.Statics.init m) \
             : Equiv.IsCStr m M.Statics.g_seps r.SEPS := by\n  static_region h_statics\n\
             specialize h_static_0 m h_statics\n\
             simp only [Equiv.IsCStr, M.Statics.g_seps] at h_static_0\n"
        ));
        assert!(s.ends_with("\nloop_cases\nloop_intro [UNFOLD, Equiv.miscCopy] 0\nloop_run"));
    }
}
