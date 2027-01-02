#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::{BTreeMap, BTreeSet};

use super::*;
use crate::equiv::chain::tests::{NAMES, classes, dispatcher, heads, host_record, linked, two};
use crate::equiv::chain::{Link, close, dispatcher_text, preconditions};
use crate::equiv::seen::resolve;

const HANDLE: Handle = Handle {
    stem: "av",
    member: "priv",
    ty: "avio.Context",
    size: "S.contextSize",
};

/// The cycle of the chain's tests with a backend that holds a context.
fn holding() -> Cycle {
    Cycle {
        held: vec![Held {
            variant: "AvGetSize".into(),
            c: "C.av_size".into(),
            rust: "k.av.get_size".into(),
            contract: "contract_fstat".into(),
            holder: Holder {
                stem: "av".into(),
                ctor: "k.m.Priv.Av".into(),
                field: "priv_".into(),
                handle: "k.avio.Context".into(),
                slot: 80,
                size: "S.contextSize".into(),
            },
        }],
        ..two()
    }
}

fn chain() -> Chain {
    Chain::new(
        &holding(),
        &dispatcher(),
        &linked(),
        &classes(),
        &heads(),
        "equiv_struct [C.f]".into(),
        vec!["k.f".into(), "k.call".into()],
    )
    .unwrap()
}

#[test]
fn a_backend_holds_the_object_whose_handle_the_port_keeps() {
    let text = "namespace k\n\n\
        inductive m.Priv where\n| Null : m.Priv\n| Av : avio.Context → m.Priv\n\n\
        structure m.Host where\n  pos : Std.I64\n  priv_ : m.Priv\n\nend k\n";
    let (defs, c_of, addressed) = (BTreeMap::new(), BTreeMap::new(), BTreeSet::new());
    let mut port = Port {
        text,
        root: "k",
        defs: &defs,
        c_of: &c_of,
        addressed: &addressed,
    };
    let want = holding().held.first().unwrap().holder.clone();
    assert_eq!(holder(&HANDLE, &host_record(), "m.Host", &port), Some(want));
    port.text = "namespace k\nend k\n";
    assert_eq!(holder(&HANDLE, &host_record(), "m.Host", &port), None);
}

#[test]
fn the_contract_is_the_one_functions_the_backend_calls() {
    let of = |cs: &[&str]| contract(&cs.iter().map(|c| (*c).to_owned()).collect::<Vec<_>>());
    assert_eq!(of(&["Ext.av_size"]).as_deref(), Some("contract_av_size"));
    assert_eq!(of(&["Ext.av_size", "Ext.b"]), None);
    assert_eq!(of(&["av_size"]), None);
    assert_eq!(of(&[]), None);
}

#[test]
fn the_predicate_lists_the_objects_bytes() {
    let p = holding().predicate();
    for part in [
        "says. One whose\n`get_size` is `av.c`'s holds an object of the outside world, whose bytes\n\
         (`S.contextSize`) the calls may write too: they are apart from the struct and what\n\
         that points to. -/\n",
        "      (v.get_size = .AeGetSize → False) →\n      \
         (v.get_size = .AvGetSize → False) →\n      \
         Chain_f names m p v [(p, 224)]\n",
        "  | av {p : Achates.Ptr} {v : k.m.Host} {q : Achates.Ptr} {k : k.avio.Context} :\n      \
         v.get_size = .AvGetSize →\n      \
         v.priv_ = k.m.Priv.Av k →\n      \
         Equiv.FieldIs m p 80 Achates.Ptr q →\n      \
         names q k.id →\n      \
         (∀ r ∈ [(q, S.contextSize)], k.Apart_host m p v r.1 r.2) →\n      \
         Chain_f names m p v [(p, 224), (q, S.contextSize)]\n",
    ] {
        assert!(p.contains(part), "{part}\n--- in ---\n{p}");
    }
}

#[test]
fn the_step_takes_the_worlds_contract_for_the_inner_call() {
    let aux = resolve(&chain().aux("f", "B\n"), false);
    let step = format!(
        "theorem f.chain_av (H : Type) (inst : k.host.Host H) {NAMES} (m : Achates.Mem) \
         [k.Ext.fstat] (contract_fstat : Y) (s : Achates.Ptr) (v_s : k.m.Host) \
         (q : Achates.Ptr) (k : k.avio.Context) (hg : v_s.get_size = .AvGetSize) \
         (hpriv : v_s.priv_ = k.m.Priv.Av k) (hq : Equiv.FieldIs m s 80 Achates.Ptr q) \
         (hk : names q k.id) (ha : ∀ r ∈ [(q, S.contextSize)], k.Apart_host m s v_s r.1 r.2) \
         (h_s : k.Rel_host m s v_s) (h_s_own : k.Own_host m s v_s) (fuel : Nat) (h : H) :\n    \
         Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(s, 224), (q, S.contextSize)] ∧ \
         y.1 = (Equiv.i64 r) ∧ k.Rel_host m' s y.2.2)\n      \
         (fun _ => @C.f ⟨(f.cyc fuel).1⟩ ⟨C.g fuel⟩ ⟨(f.cyc fuel).2⟩ fuel s) m\n      \
         (k.f inst h v_s) := by\n  \
         have h_inner := fun h : H => contract_fstat m h q k hk\n  keep_rels\n  keep_apart\n  \
         try unfold k.f\n  try unfold k.call\n  try unfold k.av.get_size\n  unfold C.f\n  \
         repeat proj_mk\n  \
         equiv_struct [f.cyc, C.av_size, k.Rel_host, k.Apart_host, k.fn_GetSizeFn]\n"
    );
    assert!(aux.contains(&step), "{step}\n--- in ---\n{aux}");
    let goes_on = resolve(&chain().aux("f", "B\n"), true);
    let inner = "have h_inner := fun (h : H) (h_sees : sees m.world h) => contract_fstat m h q k h_sees hk\n";
    assert!(goes_on.contains(inner), "{goes_on}");
    // The leaf's step rules the backend out, and the induction has its case.
    for part in [
        "(h_s_not_ae : v_s.get_size = .AeGetSize → False) \
         (h_s_not_av : v_s.get_size = .AvGetSize → False) (h_s_own : ",
        "  | leaf hb hn0 hn1 hn2 =>\n",
        "  | av hg hpriv hq hk ha =>\n    \
         intro h_s h_s_own fuel hf h\n    \
         exact f.chain_av H inst names m contract_fstat _ _ _ _ hg hpriv hq hk ha h_s h_s_own \
         fuel h\n",
    ] {
        assert!(aux.contains(part), "{part}\n--- in ---\n{aux}");
    }
}

#[test]
fn a_wrappers_theorem_rules_the_holder_out() {
    let ch = chain();
    let sl: Link = ch.cycle.links.first().unwrap().clone();
    let script = ch.link_script("g", &sl).unwrap();
    assert!(
        script.starts_with(
            "cases h_s_chain with\n\
             | leaf _ hn0 _ _ => exact (hn0 h_s_get_size).elim\n\
             | ae hg => exact nomatch h_s_get_size.symm.trans hg\n\
             | av hg => exact nomatch h_s_get_size.symm.trans hg\n\
             | @sl "
        ),
        "{script}"
    );
}

#[test]
fn the_hypotheses_in_words_tell_of_the_objects_bytes() {
    let c = holding();
    let words = preconditions(&c, "s", None);
    assert!(
        words.first().unwrap().ends_with(
            "each of them (`rs`); one of a backend of `av.c` holds an object of the outside \
             world, whose bytes (`S.contextSize`) share none with the struct or what its \
             members point to, and the call may write them too"
        ),
        "{words:?}"
    );
    // The statement and the closed values are those of any chain.
    assert!(dispatcher_text(&dispatcher(), &c, "s").is_some());
    assert!(close(&linked(), &classes(), &c, "f").is_some());
}
