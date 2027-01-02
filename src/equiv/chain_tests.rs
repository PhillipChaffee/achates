#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::{BTreeMap, BTreeSet};

use super::*;
use crate::equiv::seen::resolve;
use crate::equiv::structs::Member as Field;

/// A port with a host struct `m.Host`, two backends that keep an inner
/// host (`sl` with a relation of its own record, `ae` without), and one
/// whose record holds a host by value.
const PORT: &str = "namespace k\n\n\
    structure sl.Priv where\n  start : Std.I64\n  inner : Option m.Host\n\n\
    structure ae.Priv where\n  inner : Option m.Host\n\n\
    structure bad.Priv where\n  inner : m.Host\n\n\
    inductive m.Priv where\n| Null : m.Priv\n| Sl : sl.Priv → m.Priv\n\
    | Ae : ae.Priv → m.Priv\n| Bad : bad.Priv → m.Priv\n\n\
    structure m.Host where\n  pos : Std.I64\n  priv_ : m.Priv\n\nend k\n";

pub(super) fn field(name: &str, ty: &str, byte: u64) -> Field {
    Field {
        name: name.to_owned(),
        ty: ty.to_owned(),
        byte,
        bits: None,
    }
}

pub(super) fn host_record() -> Record {
    Record {
        tag: "host".to_owned(),
        size: 224,
        align: 8,
        members: vec![field("pos", "long:i64", 0), field("priv", "ptr<void>", 80)],
        owner: None,
    }
}

fn own(stem: &str, members: Vec<Field>) -> Record {
    Record {
        tag: "priv".to_owned(),
        size: 24,
        align: 8,
        members,
        owner: Some(stem.to_owned()),
    }
}

fn with_port<T>(f: impl FnOnce(&Port<'_>) -> T) -> T {
    let (defs, c_of, addressed) = (BTreeMap::new(), BTreeMap::new(), BTreeSet::new());
    f(&Port {
        text: PORT,
        root: "k",
        defs: &defs,
        c_of: &c_of,
        addressed: &addressed,
    })
}

#[test]
fn a_backend_whose_record_keeps_an_inner_host_wraps() {
    let sl = own(
        "sl",
        vec![
            field("start", "long:i64", 0),
            field("inner", "ptr<struct host>", 16),
        ],
    );
    let rel = Some(("k.Rel_priv_sl".to_owned(), "k.Apart_priv_sl".to_owned()));
    let w = with_port(|p| wrapper(&sl, &host_record(), "m.Host", p, rel.clone())).unwrap();
    assert_eq!(
        w,
        Wrapper {
            stem: "sl".into(),
            ctor: "k.m.Priv.Sl".into(),
            field: "priv_".into(),
            payload: "k.sl.Priv".into(),
            slot: 80,
            inner: "inner".into(),
            byte: 16,
            rel,
        }
    );
    // The port must keep the inner host as an `Option` of it.
    let bad = own("bad", vec![field("inner", "ptr<struct host>", 0)]);
    assert_eq!(
        with_port(|p| wrapper(&bad, &host_record(), "m.Host", p, None)),
        None
    );
    // A record that points to no host, or that no file owns, wraps none.
    let other = own("ae", vec![field("inner", "ptr<struct other>", 0)]);
    assert_eq!(
        with_port(|p| wrapper(&other, &host_record(), "m.Host", p, None)),
        None
    );
    let shared = Record {
        owner: None,
        ..own("ae", vec![field("inner", "ptr<struct host>", 0)])
    };
    assert_eq!(
        with_port(|p| wrapper(&shared, &host_record(), "m.Host", p, None)),
        None
    );
}

fn wrapper_of(stem: &str, var: &str, byte: u64, rel: bool) -> Wrapper {
    Wrapper {
        stem: stem.into(),
        ctor: format!("k.m.Priv.{var}"),
        field: "priv_".into(),
        payload: format!("k.{stem}.Priv"),
        slot: 80,
        inner: "inner".into(),
        byte,
        rel: rel.then(|| (format!("k.Rel_priv_{stem}"), format!("k.Apart_priv_{stem}"))),
    }
}

fn link(stem: &str, variant: &str, class: &str, c: &str, rel: bool, byte: u64) -> Link {
    Link {
        variant: variant.into(),
        class: class.into(),
        c: c.into(),
        rust: format!("k.{stem}.get_size"),
        ty: "Ptr → M I64".into(),
        arity: 1,
        wrapper: wrapper_of(stem, &stem[..1].to_uppercase(), byte, rel),
    }
}

fn cycle(links: Vec<Link>, names: bool) -> Cycle {
    Cycle {
        dispatcher: "C.f".into(),
        theorem: "f".into(),
        member: Member {
            rel: "k.Rel_host".into(),
            field: "get_size".into(),
            pred: "k.Backends_host_get_size".into(),
            names,
            keys: vec![],
            variants: vec![],
            callees: vec![],
            folded: vec![],
        },
        host: Host {
            rel: "k.Rel_host".into(),
            apart: "k.Apart_host".into(),
            own: Some("k.Own_host".into()),
            rust: "k.m.Host".into(),
            size: 224,
            unfold: vec!["k.fn_GetSizeFn".into()],
            named: "`struct host`".into(),
        },
        chain: "k.Chain_f".into(),
        links,
        held: vec![],
    }
}

/// The cycle of the tests: `sl` (whose record has a relation) through
/// `Ext.A`, `ae` (whose has none) through `Ext.B`.
pub(super) fn two() -> Cycle {
    cycle(
        vec![
            link("sl", "SlGetSize", "Ext.A", "C.a", true, 16),
            link("ae", "AeGetSize", "Ext.B", "C.b", false, 0),
        ],
        true,
    )
}

#[test]
fn a_cycles_predicate_has_a_leaf_and_a_constructor_for_each_link() {
    let c = two();
    assert_eq!(c.link("C.b").map(|l| l.variant.as_str()), Some("AeGetSize"));
    assert_eq!(c.link("C.f"), None);
    let p = c.predicate();
    for part in [
        "/-- The `struct host` at `p` and each `struct host` it wraps, as `f` reaches",
        "One\nwhose `get_size` is `sl.c`'s or `ae.c`'s keeps the inner one",
        "runs on its own backend, as `k.Backends_host_get_size` says. -/\n",
        "inductive Chain_f (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) :\n    \
         Achates.Ptr → k.m.Host → List (Achates.Ptr × Nat) → Prop\n",
        "  | leaf {p : Achates.Ptr} {v : k.m.Host} :\n      \
         k.Backends_host_get_size names m p v →\n      \
         (v.get_size = .SlGetSize → False) →\n      \
         (v.get_size = .AeGetSize → False) →\n      \
         Chain_f names m p v [(p, 224)]\n",
        "  | sl {p : Achates.Ptr} {v : k.m.Host} {q i : Achates.Ptr} {w : k.sl.Priv}\n      \
         {iv : k.m.Host} {rs : List (Achates.Ptr × Nat)} :\n      \
         v.get_size = .SlGetSize →\n      \
         v.priv_ = k.m.Priv.S w →\n      \
         w.inner = some iv →\n      \
         Equiv.FieldIs m p 80 Achates.Ptr q →\n      \
         k.Rel_priv_sl m q w →\n      \
         Equiv.FieldIs m q 16 Achates.Ptr i →\n      \
         k.Rel_host m i iv →\n      \
         k.Own_host m i iv →\n      \
         Chain_f names m i iv rs →\n      \
         (∀ r ∈ rs, k.Apart_host m p v r.1 r.2) →\n      \
         (∀ r ∈ rs, k.Apart_priv_sl m q w r.1 r.2) →\n      \
         Chain_f names m p v ((p, 224) :: rs)\n",
        "      Equiv.FieldIs m p 80 Achates.Ptr q →\n      \
         Equiv.FieldIs m q 0 Achates.Ptr i →\n",
    ] {
        assert!(p.contains(part), "{part}\n--- in ---\n{p}");
    }
    // Without a relation of its record, a link says nothing of it.
    assert!(!p.contains("k.Rel_priv_ae"), "{p}");
    // Without the world's names, the predicate takes none.
    let bare = cycle(two().links, false).predicate();
    assert!(
        bare.contains("inductive Chain_f (m : Achates.Mem) :"),
        "{bare}"
    );
    assert!(bare.contains("Chain_f m p v [(p, 224)]"), "{bare}");
}

#[test]
fn each_link_takes_its_function_from_the_closure_by_its_place() {
    let one = cycle(
        vec![link("sl", "SlGetSize", "Ext.A", "C.a", true, 16)],
        true,
    );
    assert_eq!(one.proj(0), "");
    let three = cycle(
        vec![
            link("sl", "SlGetSize", "Ext.A", "C.a", true, 16),
            link("ae", "AeGetSize", "Ext.B", "C.b", false, 0),
            link("x", "XGetSize", "Ext.X", "C.x", false, 0),
        ],
        true,
    );
    let projs: Vec<String> = (0..3).map(|k| three.proj(k)).collect();
    assert_eq!(projs, [".1", ".2.1", ".2.2"]);
}

#[test]
fn binders_split_at_the_spaces_outside_brackets() {
    assert_eq!(
        binder_groups("(a : T) [C]  {x : U} (b : (V W)) ⟨p, q⟩"),
        ["(a : T)", "[C]", "{x : U}", "(b : (V W))", "⟨p, q⟩"]
    );
    assert_eq!(bound("(a : T)"), Some("a"));
    assert_eq!(bound("(a b : T)"), None);
    assert_eq!(bound("[C]"), None);
    assert_eq!(bound("{x : U}"), None);
    assert_eq!(
        rename("f fuel ⟨g fuel⟩ fuel' a.fuel fuelx (fuel)", "fuel", "n"),
        "f n ⟨g n⟩ fuel' a.fuel fuelx (n)"
    );
    assert_eq!(rename("fuel", "fuel", "n"), "n");
    assert_eq!(
        head_args("@C.f _ ⟨C.g fuel⟩ _"),
        Some((
            "C.f".to_owned(),
            vec!["_".to_owned(), "⟨C.g fuel⟩".to_owned(), "_".to_owned()]
        ))
    );
    assert_eq!(head_args("C.f"), None);
}

pub(super) fn classes() -> Vec<String> {
    vec!["Ext.A".into(), "Ext.G".into(), "Ext.B".into()]
}

#[test]
fn a_heads_classes_of_the_cycle_take_the_closure() {
    let c = two();
    assert_eq!(
        closed_head("@C.f _ ⟨C.g fuel⟩ _", &classes(), &c, "f.cyc").as_deref(),
        Some("@C.f ⟨(f.cyc fuel).1⟩ ⟨C.g fuel⟩ ⟨(f.cyc fuel).2⟩")
    );
    // A head that applies no value, or not one to each class, is not
    // one the closure fits.
    assert_eq!(closed_head("C.f", &classes(), &c, "f.cyc"), None);
    assert_eq!(closed_head("@C.f _ _", &classes(), &c, "f.cyc"), None);
    // A class of the cycle the definition does not take.
    let other = vec!["Ext.A".into(), "Ext.G".into(), "Ext.Z".into()];
    assert_eq!(closed_head("@C.f _ _ _", &other, &c, "f.cyc"), None);
}

pub(super) const NAMES: &str = "(names : Achates.Ptr → Aeneas.Std.U64 → Prop)";

/// A dispatcher's statement as the generator writes it, before the
/// binders of its contracts.
pub(super) fn dispatcher() -> String {
    format!(
        "/-- doc -/\n\
         theorem f (H : Type) (inst : k.host.Host H) (h : H) {NAMES} (m : Achates.Mem) \
         (s : Achates.Ptr) (v_s : k.m.Host) (h_s : k.Rel_host m s v_s) \
         (h_s_backends_get_size : k.Backends_host_get_size names m s v_s) \
         (h_s_own : k.Own_host m s v_s) :\n    \
         Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(s, 224)] ∧ y.1 = (Equiv.i64 r) ∧ \
         k.Rel_host m' s y.2.2)\n      \
         (fun fuel => C.f fuel s) m\n      \
         (k.f inst h v_s) := by\n  TACTIC\n"
    )
}

#[test]
fn a_statements_parts_are_its_world_its_struct_and_its_two_sides() {
    let p = parts(&dispatcher(), "k.Rel_host", 224).unwrap();
    assert_eq!(p.pre, ["(H : Type)", "(inst : k.host.Host H)", NAMES]);
    assert_eq!(p.state.as_deref(), Some("(h : H)"));
    assert!(p.mem.is_empty());
    assert_eq!(p.arg, "s");
    assert_eq!(
        p.post,
        "(fun r m' y => Equiv.UnchangedIn m m' RS ∧ y.1 = (Equiv.i64 r) ∧ k.Rel_host m' s y.2.2)"
    );
    assert_eq!(p.rust, "k.f inst h v_s");
    // Another argument after the struct, a post that does not list the
    // struct's bytes, or no memory: not a shape the steps take.
    let more = dispatcher().replace(
        "(h_s_own : k.Own_host m s v_s)",
        "(h_s_own : k.Own_host m s v_s) (n : Achates.I32)",
    );
    assert_eq!(parts(&more, "k.Rel_host", 224), None);
    assert_eq!(parts(&dispatcher(), "k.Rel_host", 8), None);
    let no_mem = dispatcher().replace("(m : Achates.Mem)", "(m : Nat)");
    assert_eq!(parts(&no_mem, "k.Rel_host", 224), None);
}

/// The dispatcher's values: `Ext.A` and `Ext.B` (the cycle's) left
/// variables with contracts that state their own theorems, `Ext.G` given
/// its emitted definition, and a contract with the outside world.
pub(super) fn linked() -> Linked {
    Linked {
        head: "@C.f _ ⟨C.g fuel⟩ _".into(),
        binders: vec![
            "[k.Ext.A] (contract_A : X)".into(),
            NAMES.into(),
            "[k.Ext.fstat] (contract_fstat : Y)".into(),
            "[k.Ext.B] (contract_B : Z)".into(),
        ],
        contracts: vec![
            "`a` (sl.c) (`contract_A`) agrees with `k.a` as its own theorem would state".into(),
            "`fstat` (the outside world, `contract_fstat`) returns".into(),
            "`b` (ae.c) (`contract_B`) agrees with `k.b` as its own theorem would state".into(),
        ],
        rust: vec![
            ("contract_A".into(), "k.sl.get_size".into()),
            ("contract_B".into(), "k.ae.get_size".into()),
        ],
        emitted: vec!["C.g".into()],
        stated: true,
        ..Linked::default()
    }
}

pub(super) fn heads() -> BTreeMap<String, (String, Vec<String>)> {
    ["C.a", "C.b"]
        .into_iter()
        .map(|c| (c.to_owned(), (format!("@{c} _ ⟨C.g fuel⟩ _"), classes())))
        .collect()
}

fn chain() -> Chain {
    Chain::new(
        &two(),
        &dispatcher(),
        &linked(),
        &classes(),
        &heads(),
        "have h_g := @f.callee_g\nequiv_struct [C.f, k.Rel_host]".into(),
        vec!["k.f".into(), "k.call".into()],
    )
    .unwrap()
}

#[test]
fn a_chain_takes_the_world_but_not_the_cycles_own_binders() {
    let ch = chain();
    assert_eq!(ch.world, ["[k.Ext.fstat]", "(contract_fstat : Y)"]);
    assert_eq!(ch.head, "@C.f ⟨(CYC fuel).1⟩ ⟨C.g fuel⟩ ⟨(CYC fuel).2⟩");
    assert_eq!(resolve(&ch.args(), false), "H inst names m contract_fstat");
    assert_eq!(
        resolve(&ch.binders(), false),
        format!(
            "(H : Type) (inst : k.host.Host H) {NAMES} (m : Achates.Mem) [k.Ext.fstat] (contract_fstat : Y)"
        )
    );
    // A statement that binds a name the steps give a link's values, a
    // link with no head, or a head the closure does not fit: none.
    let clash = dispatcher().replace("(h : H)", "(h : H) (q : Nat)");
    let c = two();
    let made = |text: &str, heads: &BTreeMap<String, (String, Vec<String>)>, linked: &Linked| {
        Chain::new(&c, text, linked, &classes(), heads, String::new(), vec![])
    };
    assert_eq!(made(&clash, &heads(), &linked()), None);
    let mut partial = heads();
    partial.remove("C.b");
    assert_eq!(made(&dispatcher(), &partial, &linked()), None);
    let mut short = heads();
    short.insert("C.b".into(), ("@C.b _".into(), vec!["Ext.A".into()]));
    assert_eq!(made(&dispatcher(), &short, &linked()), None);
    let bare = Linked {
        head: "C.f".into(),
        ..linked()
    };
    assert_eq!(made(&dispatcher(), &heads(), &bare), None);
    assert_eq!(made("theorem f : True", &heads(), &linked()), None);
}

#[test]
fn the_closure_runs_each_link_one_call_lower() {
    let aux = resolve(&chain().aux("f", "B\n"), false);
    let cyc = "open Achates in\n\
        /-- The C functions of `f`'s cycle, each with its own parameters of the\n\
        cycle given by this closure one call lower: the C program's recursion, `n`\n\
        calls deep. -/\n\
        def f.cyc [k.Ext.fstat] : Nat → (Ptr → M I64) × (Ptr → M I64)\n  \
        | 0 => (fun _ => throw .outOfFuel, fun _ => throw .outOfFuel)\n  \
        | n + 1 =>\n    \
        (fun a1 => @C.a ⟨(f.cyc n).1⟩ ⟨C.g n⟩ ⟨(f.cyc n).2⟩ n a1,\n     \
        fun a1 => @C.b ⟨(f.cyc n).1⟩ ⟨C.g n⟩ ⟨(f.cyc n).2⟩ n a1)\n";
    assert!(aux.starts_with(cyc), "{aux}");
    // Each theorem of the steps comes under the budget line.
    assert_eq!(aux.matches("B\n/-- ").count(), 4, "{aux}");
    // One link: the closure is the function itself, not a pair.
    let one = cycle(
        vec![link("sl", "SlGetSize", "Ext.A", "C.a", true, 16)],
        true,
    );
    let ch = Chain::new(
        &one,
        &dispatcher(),
        &linked(),
        &classes(),
        &heads(),
        String::new(),
        vec![],
    )
    .unwrap();
    let aux = ch.aux("f", "");
    assert!(
        aux.contains(
            "def f.cyc [k.Ext.fstat] [k.Ext.B] : Nat → (Ptr → M I64)\n  \
             | 0 => fun _ => throw .outOfFuel\n  \
             | n + 1 =>\n    \
             fun a1 => @C.a ⟨(f.cyc n)⟩ ⟨C.g n⟩ _ n a1\n"
        ),
        "{aux}"
    );
}

#[test]
fn the_leaf_step_is_the_dispatchers_own_proof_with_the_wrappers_ruled_out() {
    let aux = resolve(&chain().aux("f", "B\n"), false);
    let leaf = format!(
        "B\n/-- The step of `f.chain` at a `struct host` that wraps none: as `f`'s own\n\
         theorem was proved, with the wrapping backends ruled out. -/\n\
         theorem f.chain_leaf (H : Type) (inst : k.host.Host H) {NAMES} (m : Achates.Mem) \
         [k.Ext.fstat] (contract_fstat : Y) (s : Achates.Ptr) (v_s : k.m.Host) \
         (h_s : k.Rel_host m s v_s) (h_s_backends_get_size : k.Backends_host_get_size names m s v_s) \
         (h_s_not_sl : v_s.get_size = .SlGetSize → False) \
         (h_s_not_ae : v_s.get_size = .AeGetSize → False) (h_s_own : k.Own_host m s v_s) \
         (fuel : Nat) (h : H) :\n    \
         Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(s, 224)] ∧ y.1 = (Equiv.i64 r) ∧ \
         k.Rel_host m' s y.2.2)\n      \
         (fun _ => @C.f ⟨(f.cyc fuel).1⟩ ⟨C.g fuel⟩ ⟨(f.cyc fuel).2⟩ fuel s) m\n      \
         (k.f inst h v_s) := by\n  \
         have h_g := @f.callee_g\n  equiv_struct [C.f, k.Rel_host]\n"
    );
    assert!(aux.contains(&leaf), "{leaf}\n--- in ---\n{aux}");
}

#[test]
fn a_link_step_takes_the_inner_call_as_a_hypothesis() {
    let aux = resolve(&chain().aux("f", "B\n"), false);
    let step = format!(
        "theorem f.chain_sl (H : Type) (inst : k.host.Host H) {NAMES} (m : Achates.Mem) \
         [k.Ext.fstat] (contract_fstat : Y) (s : Achates.Ptr) (v_s : k.m.Host) (q i : Achates.Ptr) \
         (w : k.sl.Priv) (iv : k.m.Host) (rs : List (Achates.Ptr × Nat)) \
         (hg : v_s.get_size = .SlGetSize) (hpriv : v_s.priv_ = k.m.Priv.S w) \
         (hinner : w.inner = some iv) (hq : Equiv.FieldIs m s 80 Achates.Ptr q) \
         (hw : k.Rel_priv_sl m q w) (hi : Equiv.FieldIs m q 16 Achates.Ptr i) \
         (h_i : k.Rel_host m i iv) (h_i_own : k.Own_host m i iv) \
         (ha : ∀ r ∈ rs, k.Apart_host m s v_s r.1 r.2) \
         (hb : ∀ r ∈ rs, k.Apart_priv_sl m q w r.1 r.2) (h_s : k.Rel_host m s v_s) \
         (h_s_own : k.Own_host m s v_s) (fuel : Nat) (h : H)\n    \
         (h_inner : ∀ h : H, Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' rs ∧ \
         y.1 = (Equiv.i64 r) ∧ k.Rel_host m' i y.2.2)\n      \
         (fun _ => @C.f ⟨(f.cyc fuel).1⟩ ⟨C.g fuel⟩ ⟨(f.cyc fuel).2⟩ fuel i) m\n      \
         (k.f inst h iv)) :\n    \
         Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' ((s, 224) :: rs) ∧ \
         y.1 = (Equiv.i64 r) ∧ k.Rel_host m' s y.2.2)\n      \
         (fun _ => @C.f ⟨(f.cyc (fuel + 1)).1⟩ ⟨C.g (fuel + 1)⟩ ⟨(f.cyc (fuel + 1)).2⟩ \
         (fuel + 1) s) m\n      \
         (k.f inst h v_s) := by\n  \
         keep_rels\n  keep_apart\n  try unfold k.f\n  try unfold k.call\n  \
         try unfold k.sl.get_size\n  unfold C.f\n  repeat proj_mk\n  \
         equiv_struct [f.cyc, C.a, k.Rel_host, k.Apart_host, k.Rel_priv_sl, k.Apart_priv_sl, \
         k.fn_GetSizeFn]\n"
    );
    assert!(aux.contains(&step), "{step}\n--- in ---\n{aux}");
    // A link whose record has no relation takes none, nor its apartness.
    assert!(
        aux.contains(
            "(hinner : w.inner = some iv) (hq : Equiv.FieldIs m s 80 Achates.Ptr q) \
             (hi : Equiv.FieldIs m q 0 Achates.Ptr i)"
        ),
        "{aux}"
    );
    assert!(
        aux.contains("equiv_struct [f.cyc, C.b, k.Rel_host, k.Apart_host, k.fn_GetSizeFn]\n"),
        "{aux}"
    );
}

#[test]
fn the_induction_gives_each_constructor_its_step() {
    let aux = resolve(&chain().aux("f", "B\n"), false);
    let induction = format!(
        "B\n/-- `f` on the `struct host` at `s` and each one it wraps, at any fuel no\n\
         less than their number: by induction over the chain. -/\n\
         theorem f.chain (H : Type) (inst : k.host.Host H) {NAMES} (m : Achates.Mem) \
         [k.Ext.fstat] (contract_fstat : Y) (s : Achates.Ptr) (v_s : k.m.Host)\n    \
         (rs : List (Achates.Ptr × Nat)) (h_s_chain : k.Chain_f names m s v_s rs) :\n    \
         k.Rel_host m s v_s → k.Own_host m s v_s → ∀ fuel, rs.length ≤ fuel → ∀ h : H, \n    \
         Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' rs ∧ y.1 = (Equiv.i64 r) ∧ \
         k.Rel_host m' s y.2.2)\n      \
         (fun _ => @C.f ⟨(f.cyc fuel).1⟩ ⟨C.g fuel⟩ ⟨(f.cyc fuel).2⟩ fuel s) m\n      \
         (k.f inst h v_s) := by\n  \
         induction h_s_chain with\n  \
         | leaf hb hn0 hn1 =>\n    \
         intro h_s h_s_own fuel hf h\n    \
         exact f.chain_leaf H inst names m contract_fstat _ _ h_s hb hn0 hn1 h_s_own fuel h\n  \
         | sl hg hpriv hinner hq hw hi h_i h_i_own hc ha hb ih =>\n    \
         intro h_s h_s_own fuel hf h\n    \
         simp only [List.length_cons] at hf\n    \
         obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩\n    \
         exact f.chain_sl H inst names m contract_fstat _ _ _ _ _ _ _ hg hpriv hinner hq hw hi \
         h_i h_i_own ha hb h_s h_s_own fuel h\n      \
         (ih h_i h_i_own fuel (by omega))\n  \
         | ae hg hpriv hinner hq hi h_i h_i_own hc ha ih =>\n"
    );
    assert!(aux.contains(&induction), "{induction}\n--- in ---\n{aux}");
}

#[test]
fn the_dispatchers_theorem_is_the_chain_at_its_length() {
    assert_eq!(
        resolve(&chain().dispatcher_script("f"), false),
        "exact ⟨rs.length, fun fuel hf => Equiv.agree_of_equal_const\n  \
         (f.chain H inst names m contract_fstat s v_s rs h_s_chain h_s h_s_own fuel hf h)⟩"
    );
}

#[test]
fn a_chain_in_a_world_that_goes_on_relates_it_at_every_step() {
    let aux = resolve(&chain().aux("f", "B\n"), true);
    for part in [
        "(sees : Nat → H → Prop) (m : Achates.Mem) [k.Ext.fstat]",
        "(fuel : Nat) (h : H) (h_sees : sees m.world h) :\n",
        "(h_inner : ∀ h : H, sees m.world h → Equiv.Equal",
        "∀ fuel, rs.length ≤ fuel → ∀ h : H, sees m.world h → \n",
        "intro h_s h_s_own fuel hf h h_sees\n",
        "exact f.chain_leaf H inst names sees m contract_fstat _ _ h_s hb hn0 hn1 h_s_own fuel h h_sees\n",
    ] {
        assert!(aux.contains(part), "{part}\n--- in ---\n{aux}");
    }
    assert!(
        resolve(&chain().dispatcher_script("f"), true).ends_with("h_s h_s_own fuel hf h h_sees)⟩")
    );
}

#[test]
fn a_wrappers_theorem_is_its_own_case_of_the_chain() {
    let ch = chain();
    let ae = ch.cycle.links.get(1).unwrap().clone();
    assert_eq!(
        resolve(&ch.link_script("g", &ae).unwrap(), false),
        "cases h_s_chain with\n\
         | leaf _ _ hn1 => exact (hn1 h_s_get_size).elim\n\
         | sl hg => exact nomatch h_s_get_size.symm.trans hg\n\
         | @ae _ _ q i w iv rs hg hpriv hinner hq hi h_i h_i_own hc ha =>\n  \
         refine ⟨rs.length, fun fuel hf => Equiv.agree_of_equal_const ?_⟩\n  \
         have h_inner := fun h => g.chain H inst names m contract_fstat i iv rs hc h_i h_i_own \
         fuel hf h\n  \
         clear hc\n  keep_rels\n  keep_apart\n  try unfold k.ae.get_size\n  repeat proj_mk\n  \
         equiv_struct [C.b, k.Rel_host, k.Apart_host, k.fn_GetSizeFn]"
    );
    let sl = ch.cycle.links.first().unwrap().clone();
    let script = ch.link_script("g", &sl).unwrap();
    assert!(
        script.starts_with(
            "cases h_s_chain with\n\
             | leaf _ hn0 _ => exact (hn0 h_s_get_size).elim\n\
             | ae hg => exact nomatch h_s_get_size.symm.trans hg\n\
             | @sl _ _ q i w iv rs hg hpriv hinner hq hw hi h_i h_i_own hc ha hb =>\n"
        ),
        "{script}"
    );
    assert!(
        script.ends_with(
            "equiv_struct [C.a, k.Rel_host, k.Apart_host, k.Rel_priv_sl, k.Apart_priv_sl, \
             k.fn_GetSizeFn]"
        ),
        "{script}"
    );
    let stranger = link("x", "XGetSize", "Ext.X", "C.x", false, 0);
    assert_eq!(ch.link_script("g", &stranger), None);
}

#[test]
fn a_statement_without_the_world_state_quantifies_over_none() {
    let text = dispatcher()
        .replace("(h : H) ", "")
        .replace("(k.f inst h v_s)", "(k.f inst v_s)");
    let ch = Chain::new(
        &two(),
        &text,
        &linked(),
        &classes(),
        &heads(),
        String::new(),
        vec![],
    )
    .unwrap();
    assert_eq!(ch.state(), (String::new(), String::new(), String::new()));
    let aux = ch.aux("f", "");
    assert!(aux.contains("(fuel : Nat) :\n"), "{aux}");
    assert!(aux.contains("∀ fuel, rs.length ≤ fuel → \n"), "{aux}");
    assert!(aux.contains("(h_inner : Equiv.Equal "), "{aux}");
    let ae = ch.cycle.links.get(1).unwrap().clone();
    assert!(
        ch.link_script("g", &ae).unwrap().contains(
            "have h_inner := g.chain H inst names m contract_fstat i iv rs hc h_i h_i_own fuel hf\n"
        ),
        "{}",
        ch.link_script("g", &ae).unwrap()
    );
}

#[test]
fn closing_the_cycle_drops_its_contracts_and_gives_its_functions_the_closure() {
    let c = two();
    let closed = close(&linked(), &classes(), &c, "f").unwrap();
    assert_eq!(
        closed.head,
        "@C.f ⟨(f.cyc fuel).1⟩ ⟨C.g fuel⟩ ⟨(f.cyc fuel).2⟩"
    );
    assert_eq!(
        closed.binders,
        [NAMES, "[k.Ext.fstat] (contract_fstat : Y)"]
    );
    assert_eq!(
        closed.contracts,
        ["`fstat` (the outside world, `contract_fstat`) returns"]
    );
    assert!(closed.rust.is_empty());
    assert!(!closed.stated);
    assert_eq!(closed.emitted, ["C.g", "C.a", "C.b"]);
    let bare = Linked {
        head: "C.f".into(),
        ..linked()
    };
    assert!(close(&bare, &classes(), &c, "f").is_none());
}

#[test]
fn the_statements_take_the_chain_for_the_backends() {
    let c = two();
    let d = dispatcher_text(&dispatcher(), &c, "s").unwrap();
    assert!(
        d.contains(
            "(h_s : k.Rel_host m s v_s) (rs : List (Achates.Ptr × Nat)) \
             (h_s_chain : k.Chain_f names m s v_s rs) (h_s_own : k.Own_host m s v_s) :"
        ),
        "{d}"
    );
    assert!(d.contains("Equiv.UnchangedIn m m' rs ∧"), "{d}");
    assert!(!d.contains("Backends"), "{d}");
    // A dispatcher without the backends' hypothesis, or a post without
    // the struct's bytes, is not a chain's.
    let plain = dispatcher().replace(
        " (h_s_backends_get_size : k.Backends_host_get_size names m s v_s)",
        "",
    );
    assert_eq!(dispatcher_text(&plain, &c, "s"), None);
    let wide = dispatcher().replace("[(s, 224)]", "[(s, 8)]");
    assert_eq!(dispatcher_text(&wide, &c, "s"), None);
    // A wrapping backend's: its own backend's hypothesis gives way to the
    // chain's, which says which function its member holds.
    let w = "/-- doc -/\n\
        theorem a (H : Type) (inst : k.host.Host H) (h : H) (m : Achates.Mem) (s : Achates.Ptr) \
        (v_s : k.m.Host) (h_s : k.Rel_host m s v_s) (h_s_backend : k.Backend_sl (k.f m) s v_s) \
        (h_s_own : k.Own_host m s v_s) :\n    \
        Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(s, 224)] ∧ y.1 = (Equiv.i64 r))\n      \
        (fun fuel => C.a fuel s) m\n      \
        (k.a inst h v_s) := by\n  TACTIC\n";
    let sl = c.links.first().unwrap();
    let t = link_text(w, &c, sl, "s").unwrap();
    assert!(
        t.contains(&format!(
            "(h : H) {NAMES} (m : Achates.Mem) (s : Achates.Ptr) (v_s : k.m.Host) \
             (h_s : k.Rel_host m s v_s) (rs : List (Achates.Ptr × Nat)) \
             (h_s_chain : k.Chain_f names m s v_s rs) (h_s_get_size : v_s.get_size = .SlGetSize) \
             (h_s_own : k.Own_host m s v_s) :"
        )),
        "{t}"
    );
    assert!(t.contains("Equiv.UnchangedIn m m' rs ∧"), "{t}");
    // The world's names are bound once.
    assert_eq!(t.matches(NAMES).count(), 1, "{t}");
    let named = w.replace("(m : Achates.Mem)", &format!("{NAMES} (m : Achates.Mem)"));
    let t = link_text(&named, &c, sl, "s").unwrap();
    assert_eq!(t.matches(NAMES).count(), 1, "{t}");
    let unnamed = cycle(two().links, false);
    let t = link_text(w, &unnamed, sl, "s").unwrap();
    assert!(!t.contains(NAMES), "{t}");
    assert!(t.contains("(h_s_chain : k.Chain_f m s v_s rs)"), "{t}");
    assert_eq!(link_text(&w.replace("h_s :", "h_t :"), &c, sl, "s"), None);
    assert_eq!(group_end("(a (b) c) d", 0), Some(9));
    assert_eq!(group_end("(a (b c", 0), None);
    assert_eq!(group_end("a) b", 0), None);
}

#[test]
fn a_wrappers_theorem_needs_every_name_the_steps_take() {
    let ch = chain();
    let c = two();
    let closed = close(&linked(), &classes(), &c, "f").unwrap();
    let text = crate::equiv::links::apply(
        &dispatcher_text(&dispatcher(), &c, "s").unwrap(),
        "C.f",
        &closed,
    );
    assert!(ch.takes(&text), "{text}");
    let without = text.replace("(contract_fstat : Y)", "");
    assert!(!ch.takes(&without), "{without}");
    assert!(!ch.takes("no theorem"));
}

#[test]
fn the_hypotheses_in_words_name_the_chain_and_the_wrapper() {
    let c = two();
    let d = preconditions(&c, "s", None);
    assert_eq!(
        d,
        [
            "`s` and each `struct host` it wraps (the inner one of a backend of `sl.c` or `ae.c`) \
          are as `k.Chain_f` says: one that wraps none runs on its own backend, and each inner \
          one, its struct and what its members point to share no byte with the outer one, what \
          that one's members point to, or the backend's own record; the call may write the \
          bytes of each of them (`rs`)"
        ]
    );
    let w = preconditions(&c, "s", c.links.first());
    assert_eq!(w.len(), 2);
    assert_eq!(
        w.get(1).map(String::as_str),
        Some("the function `get_size` of `s` is `sl.c`'s")
    );
}

#[test]
fn each_links_head_comes_from_its_own_values() {
    let c = two();
    let linked_of = |name: &str| {
        Some((
            Linked {
                head: format!("@{name} _"),
                ..Linked::default()
            },
            vec!["Ext.A".to_owned()],
        ))
    };
    let heads = link_heads(&c, &linked_of).unwrap();
    assert_eq!(
        heads.get("C.b"),
        Some(&("@C.b _".to_owned(), vec!["Ext.A".to_owned()]))
    );
    let none = |_: &str| None;
    assert_eq!(link_heads(&c, &none), None);
}
