#![expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;

use super::super::{script, template};
use super::*;
use crate::equiv::lean;
use crate::equiv::shape::Passed;
use crate::equiv::structs::Record;

/// The committed C and port of `lang_compare`, `canonicalize` and glibc's
/// `bsearch`.
const LANGUAGE_C: &str = include_str!("../../../pilot/misc/Misc/Misc/Language_c.lean");
const BSEARCH_C: &str = include_str!("../../../pilot/misc/Misc/Sys/Stdlib_bsearch_h.lean");
const RUST: &str = include_str!("../testdata/MiscRec/RmpvMisc.lean");

const INIT: &str = "Misc.Statics.init";

/// The facts of the table that the scripts state: the entries are the
/// port's, and where the string that a function reads is.
const ROW: &str = "(fun (a : rmpv_misc.language.Lang) => \
                   a.match_s.val ++ [a.match_l] ++ a.canonical_s.val ++ [a.canonical_l])";

fn defs(text: &str) -> BTreeMap<String, Def> {
    let all = lean::parse(text).into_iter();
    all.map(|d| (d.name.clone(), d)).collect()
}

fn c_defs() -> BTreeMap<String, Def> {
    defs(LANGUAGE_C)
        .into_iter()
        .chain(defs(BSEARCH_C))
        .collect()
}

fn table() -> RowTable {
    let lang = Record {
        tag: "lang".to_owned(),
        size: 8,
        align: 1,
        members: vec![],
        owner: None,
    };
    let r = defs(RUST);
    let array = r.get("rmpv_misc.language.tables.LANGMAP").expect("array");
    let c = "Misc.Statics.g_Misc_Language_c_langmap";
    RowTable::of(c, (&lang, 206), array, ("rmpv_misc", RUST)).expect("a table")
}

fn summary(name: &str, tactic: &str) -> Summary {
    let text = format!(
        "theorem {name} (m : Achates.Mem) :\n    Equiv.Equal (fun r m' y => y = Equiv.i32 r)\n      \
         (fun fuel => C.{name} fuel) m\n      (R.{name}) := by\n  TACTIC\n"
    );
    Summary::of(name, &text, tactic.to_owned(), vec![], name).expect("a summary")
}

/// The script of the C function `c` against `rust`, whose one callee has
/// the theorem `callee`.
fn of(c: &Def, rust: &str, passed: &[(&str, Passed)], callee: Summary) -> Option<String> {
    let passed: Vec<(String, Passed)> = passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
    let (r_defs, callees) = (defs(RUST), [callee]);
    let site = Site {
        c_def: c,
        passed: &passed,
        callees: &callees,
        unfolded: &[],
        rust,
        r_defs: &r_defs,
        tables: &[("lang".to_owned(), table())].into(),
        init: INIT,
        host: &[],
        contracts: &[],
        libc: &[],
        statics: &[],
        moved: false,
        texts: &[],
        guess: None,
    };
    script(template(c, &passed)?, &site)
}

/// The theorem of the search `canonicalize` makes, with the caller's body
/// edited.
fn searched(edit: impl Fn(&str) -> String) -> Option<Summary> {
    let (c, r) = (c_defs(), defs(RUST));
    let mut caller = c.get("Misc.Misc.Language_c.canonicalize")?.clone();
    caller.body = edit(&caller.body);
    let bsearch = c.values().find(|d| searches(d))?;
    let linked = Linked {
        head: format!("@{} ⟨C.lang_compare fuel⟩ _", bsearch.name),
        binders: vec!["[Misc.Ext.«int(*)(const_void*)»]".to_owned()],
        ..Linked::default()
    };
    let search = Search {
        caller: &caller,
        c: (bsearch, &linked),
        table: &table(),
        compare: &summary("lang_compare", "its_proof"),
        port: r.get("rmpv_misc.language.canonicalize_loop")?,
    };
    search.theorem(INIT)
}

#[test]
fn the_function_that_compares_reads_the_string_the_port_reads() {
    let c = c_defs();
    let compare = c.get("Misc.Misc.Language_c.lang_compare").expect("the C");
    let args = [("key", Passed::BstrRead), ("lang", Passed::Entry)];
    let rust = "rmpv_misc.language.lang_compare";
    let s = of(compare, rust, &args, summary("bstrcasecmp", "its_proof")).expect("a script");
    let rows = "rmpv_misc.language.tables.LANGMAP.val";
    let end = format!(
        "have h_rows (m : Achates.Mem) (h_statics : Equiv.StaticsReady {INIT} m) : \
         Equiv.IsRows m Misc.Statics.g_Misc_Language_c_langmap 8 206 {ROW} {rows} := by\n  \
         static_rows h_statics\nspecialize h_rows m h_statics\n\
         have h_text : ∀ a ∈ {rows}, Equiv.RowStr ({ROW} a) 0 3 a.match_s.val a.match_l := by\n  \
         decide +kernel\n\
         sim_row_compare h_key h_lang rows h_rows text h_text compare h_bstrcasecmp port {rust}"
    );
    assert!(s.starts_with("have h_bstrcasecmp "), "{s}");
    assert!(s.ends_with(&end), "{s}");
    // The arguments the other way round.
    let swapped = [("lang", Passed::Entry), ("key", Passed::BstrRead)];
    let callee = summary("bstrcasecmp", "its_proof");
    assert_eq!(of(compare, rust, &swapped, callee), None);
}

#[test]
fn the_search_is_stated_as_its_caller_makes_it() {
    let s = searched(str::to_owned).expect("a theorem");
    assert_eq!(s.name, "bsearch");
    assert!(
        s.binders.ends_with(
            "(key : Achates.Ptr) (s_key : Aeneas.Std.Slice Aeneas.Std.U8) \
             (h_key : Equiv.BstrIn m key s_key) (inst_intconst_void : \
             Misc.Ext.«int(*)(const_void*)»)"
        ),
        "{}",
        s.binders
    );
    let found = "(Equiv.Found Misc.Statics.g_Misc_Language_c_langmap 8 206 \
                 rmpv_misc.language.tables.LANGMAP.val (fun a => a.canonical_s.val) \
                 (fun a => a.canonical_l) s_key)";
    assert_eq!(
        s.statement,
        format!(
            "Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ {found} r y) (fun fuel => \
             @Misc.Sys.Stdlib_bsearch_h.bsearch ⟨C.lang_compare fuel⟩ _ fuel key \
             Misc.Statics.g_Misc_Language_c_langmap (206 : Achates.U64) (8 : Achates.U64) \
             (Achates.Ptr.fn \"Misc.Language_c.lang_compare\")) m \
             (rmpv_misc.language.canonicalize_loop s_key 0#usize 206#usize)"
        )
    );
    assert!(
        s.tactic
            .starts_with("have h_lang_compare (m : Achates.Mem) : "),
        "{}",
        s.tactic
    );
    assert!(
        s.tactic
            .contains(" a) 4 7 a.canonical_s.val a.canonical_l := by"),
        "{}",
        s.tactic
    );
    assert!(
        s.tactic.ends_with(&format!(
            "sim_bsearch h_key s_key rows h_rows 8 206 text h_text compare h_lang_compare found \
             {found} port rmpv_misc.language.canonicalize_loop"
        )),
        "{}",
        s.tactic
    );
}

#[test]
fn a_search_of_another_table_or_with_another_function_has_no_theorem() {
    for (from, to) in [
        ("langmap t1", "other t1"),
        ("(8 : U64) (Ptr.fn", "(4 : U64) (Ptr.fn"),
        ("lang_compare\")", "other_compare\")"),
    ] {
        assert!(
            searched(|b| {
                assert!(b.contains(from), "{from}");
                b.replace(from, to)
            })
            .is_none(),
            "{from}"
        );
    }
}

#[test]
fn the_function_that_looks_up_takes_the_search_as_a_step() {
    let c = c_defs();
    let lookup = c.get("Misc.Misc.Language_c.canonicalize").expect("the C");
    let search = searched(str::to_owned).expect("a theorem");
    let rust = "rmpv_misc.language.canonicalize";
    let s = of(lookup, rust, &[("lang", Passed::Bstr)], search).expect("a script");
    assert!(s.starts_with("have h_bsearch "), "{s}");
    assert!(
        s.ends_with(&format!(
            "sim_find_row h_lang rows h_rows 8 206 text h_text search h_bsearch port {rust}"
        )),
        "{s}"
    );
}
