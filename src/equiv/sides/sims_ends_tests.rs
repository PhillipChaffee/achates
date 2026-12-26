use super::*;
use crate::equiv::sides::sims::ends::{TEMPLATES, ends, passed};

const BSTR_H: &str = include_str!("../../../pilot/misc/Misc/Misc/Bstr_h.lean");
const BSTR_H3: &str = include_str!("../../../pilot/misc/Misc/Misc/Bstr_h/Part3.lean");

const VIEW: &str = "(str : Achates.Agg) (s_str : T) (h_str : Equiv.IsBstr m str s_str)";
const AT: &str = "(s : Achates.Ptr) (s_s : T) (h_s : Equiv.BstrIn m s s_s)";

/// The theorem of `c`, cut short, and the script of the template that
/// takes `c` in `text`, whose callees are `callees`.
fn ended(
    text: &str,
    c: &str,
    (binders, relation): (&str, &str),
    callees: &[&str],
) -> Option<(Summary, String)> {
    let name = c.rsplit('.').next()?;
    let (c_defs, r_defs) = (defs(text), defs(RUST));
    let c_def = c_defs.get(c)?;
    let h = summary(&(name, binders, relation));
    let passed = passed(c_def, &h);
    let kinds: Vec<Passed> = passed.iter().map(|(_, k)| *k).collect();
    let ops = ops(&c_def.body);
    let t = TEMPLATES.iter().find(|t| t.takes.takes(&kinds, &ops))?;
    let steps: Vec<Summary> = callees
        .iter()
        .map(|n| summary(&(n, VIEW, "Equiv.IsBstr m' r y")))
        .collect();
    let site = Site {
        passed: &passed,
        callees: &steps,
        unfolded: &[],
        rust: "R.f",
        r_defs: &r_defs,
        tables: &BTreeMap::new(),
        init: "Misc.Statics.init",
        host: &[],
        contracts: &[],
        libc: &[],
        statics: &[],
        moved: false,
        c_def,
        texts: &[],
        guess: None,
    };
    Some((ends(h, &passed)?, script(t, &site)?))
}

#[test]
fn a_view_with_its_start_cut_off_ends_where_it_ended() {
    let c = "Misc.Misc.Bstr_h.bstr_cut";
    let binders = format!("{VIEW} (n : Achates.I32)");
    let theorem = (binders.as_str(), "Equiv.IsBstr m' r y");
    let (h, s) = ended(BSTR_H, c, theorem, &[]).expect("a script");
    let end = "Equiv.IsBstr m' r y ∧ Equiv.SameBlock [str] r ∧ Equiv.SameEnd str r) (fun fuel";
    assert!(h.statement.contains(end), "{}", h.statement);
    assert_eq!(s, "sim_cut h_str s_str n port R.f");
    // The same operations with the first comparison another.
    let other = with("(decide (n_v < ", "(decide (n_v ≤ ")(BSTR_H);
    assert!(ended(&other, c, theorem, &[]).is_none());
}

#[test]
fn a_prefix_eaten_leaves_the_end_of_the_view() {
    let stays = "Equiv.BstrIn m' s y.2 ∧ Equiv.ViewStays m m' s) (fun fuel";
    let relation = "y.1 = r ∧ Equiv.BstrIn m' s y.2";
    let binders = format!(
        "{AT} (v_prefix : Achates.Agg) (s_v_prefix : T) \
         (h_v_prefix : Equiv.IsBstr m v_prefix s_v_prefix)"
    );
    let callees = ["bstr_startswith", "bstr_cut"];
    let c = "Misc.Misc.Bstr_c.bstr_eatstart";
    let (h, s) = ended(BSTR_C, c, (&binders, relation), &callees).expect("a script");
    assert!(h.statement.contains(stays), "{}", h.statement);
    assert!(
        s.ends_with("sim_eat h_s prefix h_v_prefix test h_bstr_startswith cut h_bstr_cut port R.f"),
        "{s}"
    );

    let binders = format!(
        "{AT} (v_prefix : Achates.Ptr) (s_v_prefix : T) \
         (h_v_prefix : Equiv.IsCStr m v_prefix s_v_prefix)"
    );
    let callees = ["bstr0", "bstr_eatstart"];
    let c = "Misc.Misc.Bstr_h.bstr_eatstart0";
    let (h, s) = ended(BSTR_H3, c, (&binders, relation), &callees).expect("a script");
    assert!(h.statement.contains(stays), "{}", h.statement);
    let end = "sim_eat0 h_s other h_s_v_prefix view h_bstr0 eat h_bstr_eatstart port R.f";
    assert!(s.ends_with(end), "{s}");
}

#[test]
fn a_function_that_returns_no_view_has_no_end() {
    let view = [("str".to_owned(), Passed::Bstr)];
    assert!(ends(summary(&("f", VIEW, "y = r")), &view).is_none());
    // A pointer's `struct bstr` whose view the theorem does not give back.
    let at = [("s".to_owned(), Passed::BstrRef)];
    assert!(ends(summary(&("f", AT, "y = r")), &at).is_none());
}
