#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::{BTreeMap, BTreeSet};

use super::proof::{self, Steps};
use super::*;
use crate::equiv::chain::Host;
use crate::equiv::dispatch::Member;
use crate::equiv::lean;
use crate::equiv::links::Linked;
use crate::equiv::seen::resolve;
use crate::equiv::structs::Member as Field;

/// A port with a host struct `m.Host` and two backends that keep others:
/// `sl` one, and `co` a vector of them.
const PORT: &str = "namespace k\n\n\
    structure sl.Priv where\n  start : Std.I64\n  inner : Option m.Host\n\n\
    structure co.Priv where\n  parts : alloc.vec.Vec m.Host\n  size : Std.I64\n\n\
    inductive m.Priv where\n| Null : m.Priv\n| Sl : sl.Priv → m.Priv\n\
    | Co : co.Priv → m.Priv\n\n\
    structure m.Host where\n  pos : Std.I64\n  priv_ : m.Priv\n\n\
    def m.close {H : Type} (hostHostInst : host.Host H) (h : H) (s : m.Host) : \
    Result (H × m.Host) :=\n  match s.close with\n  | m.CloseFn.Null => ok (h, s)\n  \
    | _ => b.call_close hostHostInst h s\n\n\
    def b.call_close {H : Type} (hostHostInst : host.Host H) (h : H) (s : m.Host) : \
    Result (H × m.Host) :=\n  match s.close with\n  | m.CloseFn.Null => fail panic\n  \
    | m.CloseFn.Sl => sl.s_close hostHostInst h s\n  | m.CloseFn.Co => co.s_close hostHostInst h s\n  \
    | m.CloseFn.Fi => fi.s_close hostHostInst h s\n\n\
    def sl.s_close {H : Type} (hostHostInst : host.Host H) (h : H) (s : m.Host) : \
    Result (H × m.Host) :=\n  ok (h, s)\n\n\
    def co.s_close {H : Type} (hostHostInst : host.Host H) (h : H) (s : m.Host) : \
    Result (H × m.Host) :=\n  ok (h, s)\n\n\
    def fi.s_close {H : Type} (hostHostInst : host.Host H) (h : H) (s : m.Host) : \
    Result (H × m.Host) :=\n  ok (h, s)\n\n\
    def co.s_close_loop {H : Type} (hostHostInst : host.Host H) \
    (iter : alloc.vec.into_iter.IntoIter m.Host) (h : H) : Result H := do\n  \
    let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter\n  match o with\n  \
    | none => ok h\n  | some _ =>\n    let h1 ← m.free hostHostInst h o\n    \
    co.s_close_loop hostHostInst iter1 h1\n\n\
    def m.free {H : Type} (hostHostInst : host.Host H) (h : H) (s : Option m.Host) : \
    Result H := do\n  match s with\n  | none => ok h\n  | some s1 =>\n    \
    let (h1, s2) ← m.close hostHostInst h s1\n    hostHostInst.give_back h1 s2\npartial_fixpoint\n\nend k\n";

fn field(name: &str, ty: &str, byte: u64) -> Field {
    Field {
        name: name.to_owned(),
        ty: ty.to_owned(),
        byte,
        bits: None,
    }
}

fn host_record() -> Record {
    Record {
        tag: "host".to_owned(),
        size: 224,
        align: 8,
        members: vec![field("pos", "long:i64", 0), field("priv", "ptr<void>", 80)],
        owner: None,
    }
}

fn concat_record(count: &str) -> Record {
    Record {
        tag: "priv".to_owned(),
        size: 24,
        align: 8,
        members: vec![
            field("parts", "ptr<ptr<struct host>>", 0),
            field(count, "int:i32", 8),
            field("size", "long:i64", 16),
        ],
        owner: Some("co".to_owned()),
    }
}

fn with_port<T>(f: impl FnOnce(&Port<'_>) -> T) -> T {
    let defs = lean::parse(PORT)
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect();
    let (c_of, addressed) = (BTreeMap::new(), BTreeSet::new());
    f(&Port {
        text: PORT,
        root: "k",
        defs: &defs,
        c_of: &c_of,
        addressed: &addressed,
    })
}

#[test]
fn a_function_frees_where_the_one_destructor_it_may_run_is_the_ciphers() {
    let run = |dtor: &str| {
        format!(
            "do\n  Talloc.ta_free_run (fun d p => match d with\n    | Ptr.fn \"{dtor}\" => \
             X.call p\n    | _ => unsupported \"no\") s_v\n  match f with\n    | Ptr.fn \"C.g\" => ok"
        )
    };
    assert!(frees(&run(DTOR)));
    // Another destructor's run needs a contract of its own.
    assert!(!frees(&run("Stream.Stream_c.other")));
    assert!(!frees(&format!("{}\n{}", run(DTOR), run("C.other"))));
    // A tree the emitter knows to hold no destructor is freed as before.
    assert!(!frees("do\n  Talloc.ta_free s_v\n  pure ()"));
}

#[test]
fn a_record_with_a_counted_array_of_structs_keeps_each() {
    let kept = |r: &Record| with_port(|p| array(r, &host_record(), "m.Host", p, "k.co.s_close"));
    let (w, keeps) = kept(&concat_record("num_parts")).unwrap();
    assert_eq!(
        (w.stem.as_str(), w.inner.as_str(), w.byte),
        ("co", "parts", 0)
    );
    assert_eq!((w.ctor.as_str(), w.slot), ("k.m.Priv.Co", 80));
    assert_eq!(keeps, Keeps::Each { count: 8 });
    // The count must be the member that counts this array.
    assert_eq!(kept(&concat_record("n")), None);
}

#[test]
fn the_ports_freeing_function_is_taken_apart() {
    let side = |arms: &[&str], ty: &str| {
        with_port(|p| port_side(p.defs.get("k.m.free").unwrap(), ty, arms, p))
    };
    let arms = ["k.sl.s_close", "k.co.s_close", "k.fi.s_close"];
    assert_eq!(
        side(&arms, "m.Host"),
        Some(PortSide {
            host: "k.host.Host".into(),
            close: "k.m.close".into(),
            call: "k.b.call_close".into(),
            free: "give_back".into(),
        })
    );
    // Its callee must call the function of every variant, and the struct it
    // takes must be the one the member is of.
    assert_eq!(side(&["k.sl.s_close", "k.z.s_close"], "m.Host"), None);
    assert_eq!(side(&arms, "m.Other"), None);
}

fn link(stem: &str, variant: &str, class: &str, c: &str, wrapper: Wrapper) -> Link {
    Link {
        variant: variant.into(),
        class: class.into(),
        c: c.into(),
        rust: format!("k.{stem}.s_close"),
        ty: "Ptr → M Unit".into(),
        arity: 1,
        wrapper,
    }
}

/// The closing of the tests: `sl` keeps one struct, `co` an array of them,
/// and `fi` none, on a backend whose state names a handle of the world.
fn closing() -> Closing {
    let sl = Wrapper {
        stem: "sl".into(),
        ctor: "k.m.Priv.Sl".into(),
        field: "priv_".into(),
        payload: "k.sl.Priv".into(),
        slot: 80,
        inner: "inner".into(),
        byte: 16,
        rel: None,
    };
    let (co, each) = with_port(|p| {
        array(
            &concat_record("num_parts"),
            &host_record(),
            "m.Host",
            p,
            "k.co.s_close",
        )
    })
    .unwrap();
    let links = vec![
        link("sl", "SlClose", "Ext.A", "C.a", sl),
        link("co", "CoClose", "Ext.B", "C.b", co),
    ];
    let leaf = Leaf {
        ends: false,
        variant: "FiClose".into(),
        c: "C.f_close".into(),
        rust: "k.fi.s_close".into(),
        backend: BackendArg {
            pred: "k.Backend_fi".into(),
            rel: None,
            takes: Some(Takes::Names),
            field: "priv_".into(),
            variant: "m.Priv.Fi".into(),
            matchers: vec![],
        },
    };
    Closing {
        cycle: Cycle {
            dispatcher: "C.frees".into(),
            theorem: "frees".into(),
            member: Member {
                rel: "k.Rel_host".into(),
                field: "close".into(),
                pred: "k.Backends_host_close".into(),
                names: true,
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
                unfold: vec![],
                named: "`struct host`".into(),
            },
            chain: "k.Chain_frees".into(),
            held: vec![],
            links: links.clone(),
        },
        rust: "k.m.free".into(),
        arms: vec![
            Arm::Keeper(Box::new(links[0].clone()), Keeps::One),
            Arm::Leaf(leaf),
            Arm::Keeper(Box::new(links[1].clone()), each),
        ],
        map: "k.fn_CloseFn".into(),
        byte: 48,
        slot: 80,
        port: PortSide {
            host: "k.host.Host".into(),
            close: "k.m.close".into(),
            call: "k.b.call_close".into(),
            free: "give_back".into(),
        },
    }
}

fn holds(text: &str, parts: &[&str]) {
    for part in parts {
        assert!(text.contains(part), "no\n{part}\nin\n{text}");
    }
}

#[test]
fn the_definitions_say_what_a_struct_holds_and_which_it_keeps() {
    let text = module(&["Equiv.Wraps".to_owned()], "k", &[closing()]);
    holds(
        &text,
        &[
            "import Equiv.Wraps\n",
            "namespace k\n",
            "def Closes_host (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) (b : Nat)\n",
            "  Equiv.TaTree m b ∧\n",
            "  (∀ q, Equiv.FieldIs m (.obj b 0) 80 Achates.Ptr q → Equiv.PtrIn own q) ∧\n  \
             (∀ x ∈ xs, Equiv.CtxAt m x) ∧\n  \
             (v.close = .FiClose → k.Backend_fi names m (.obj b 0) v) ∧\n  \
             (xs = [])\n",
            "  match v.close with\n  \
             | .SlClose => ∃ q w, v.priv_ = k.m.Priv.Sl w ∧\n      \
             Equiv.FieldIs m p 80 Achates.Ptr q ∧ Equiv.OneKid m q 16 w.inner ks\n  \
             | .CoClose => ∃ q w, v.priv_ = k.m.Priv.Co w ∧\n      \
             Equiv.FieldIs m p 80 Achates.Ptr q ∧ Equiv.ArrayKids m own q 0 8 w.parts.val ks\n  \
             | _ => ks = []\n",
            "def Chain_frees (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) \
             (p : Achates.Ptr)\n",
            "  | none => p = .null ∧ rs = []\n",
            "  | some v => ∃ us, Equiv.Wraps (k.Closes_host names) k.Kept_host m p v rs us\n",
            "\nend k\n",
        ],
    );
    assert!(closing().named_in(" k.Chain_frees names m s v rs"));
    assert!(!closing().named_in(" k.Chain_other names m s v rs"));
}

#[test]
fn a_closing_function_that_ends_a_context_frees_one_block_more() {
    let mut c = closing();
    for a in &mut c.arms {
        if let Arm::Leaf(l) = a {
            l.ends = true;
        }
    }
    let text = module(&[], "k", &[c]);
    holds(
        &text,
        &["  (v.close = .FiClose → ∃ c, xs = [c] ∧\n    \
             Equiv.FieldIs m (.obj b 0) 80 Achates.Ptr (.obj c 0) ∧ \
             k.Backend_fi names m (.obj b 0) v) ∧\n  \
             (v.close ≠ .FiClose → xs = [])\n"],
    );
}

#[test]
fn the_freeing_functions_frame_lets_the_kept_structs_die() {
    let c = closing();
    let text = c.free_text("frees", "s");
    holds(
        &text,
        &[
            "/-- `C.frees` and `k.m.free`. Shape: a struct, or NULL, freed with each struct its \
             backend keeps, the port's outside world. -/\n",
            "theorem frees (H : Type) (inst : k.host.Host H) (h : H) ",
            "(h_s : k.Chain_frees names m s v_s rs)",
            "(h_free : k.m.free inst h v_s = k.m.free (Equiv.frees inst) h v_s) :\n    \
             Equiv.Equal (fun r m' y => Equiv.Freed m m' rs)\n      \
             (fun fuel => C.frees fuel s) m\n      (k.m.free inst h v_s) := by\n",
        ],
    );
    // A closing function gives its struct back, closed; its caller frees it.
    let (l, _) = c.keeper("C.b").unwrap();
    let text = c.keeper_text("b_close", l, "s");
    holds(
        &text,
        &[
            "(h_s : k.Chain_frees names m s (some v_s) rs) (h_s_close : v_s.close = .CoClose) \
             (h_free : k.co.s_close inst h v_s = k.co.s_close (Equiv.frees inst) h v_s) :\n",
            "(fun r m' y => Equiv.Freed m m' rs.tail ∧ k.Rel_host m' s y.2)\n      \
             (fun fuel => C.b fuel s) m\n",
        ],
    );
    assert!(c.keeper("C.f_close").is_none());
    let words = c.preconditions("s", None);
    assert_eq!(words.len(), 2, "{words:?}");
    assert!(words[1].contains("(`h_free`"), "{words:?}");
    let words = c.preconditions("s", Some(l));
    assert_eq!(words[1], "`v_s.close` is `CoClose`");
    assert!(words[2].contains("(`h_free`"), "{words:?}");
}

/// The freeing function's values: `av_free`'s contract, and the closers of
/// the tests' closing, `own` of whose classes are the cycle's.
fn linked() -> (Linked, Vec<String>) {
    let mut l = Linked {
        head: "@C.frees ⟨C.f_close fuel⟩ _ _".into(),
        ..Linked::default()
    };
    l.binders = vec![
        "[Ext.av_free]".into(),
        "(contract_av_free : Equiv.Host.avFree Ext.av_free.call)".into(),
        "[C.Ext.A] (contract_A : X)".into(),
        "[C.Ext.B] (contract_B : X)".into(),
    ];
    let classes = ["Ext.F", "Ext.A", "Ext.B"].map(str::to_owned).to_vec();
    (l, classes)
}

fn steps(leaf: &str) -> Option<Steps> {
    let (l, classes) = linked();
    let both = ["Ext.A", "Ext.B"].map(str::to_owned).to_vec();
    let heads = ["C.a", "C.b"]
        .map(|c| (c.to_owned(), (format!("@{c} _ _"), both.clone())))
        .into();
    let leaves = BTreeMap::from([("C.f_close".to_owned(), (leaf.to_owned(), "s".to_owned()))]);
    Steps::new(&closing(), &l, &classes, &heads, &leaves)
}

const LEAF: &str = "/-- doc -/\ntheorem f_close (H : Type) (inst : k.host.Host H) (h : H) \
    (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) (s : Achates.Ptr) \
    (v_s : k.m.Host) (h_s : k.Rel_host m s v_s) (h_s_backend : k.Backend_fi names m s v_s) \
    (h_s_own : k.Own_host m s v_s) :\n    Equiv.Equal R\n      (fun fuel => C) m\n      (r) := by\n";

#[test]
fn each_variants_step_runs_what_its_function_does() {
    let steps = steps(LEAF).expect("the steps take the leaf's theorem");
    let marked = steps.aux("t", "BUDGET\n");
    let aux = resolve(&marked, false);
    holds(
        &aux,
        &[
            // The recursion, one call lower.
            "def t.cyc [Ext.av_free] : Nat → (Ptr → M Unit) × (Ptr → M Unit)\n",
            "abbrev t.at [Ext.av_free] (fuel : Nat) (s : Achates.Ptr) : Achates.M Unit :=\n  \
             @C.frees ⟨C.f_close fuel⟩ ⟨(t.cyc fuel).1⟩ ⟨(t.cyc fuel).2⟩ fuel s\n",
            // The emitted code of each.
            "(∀ s, t.at (fuel + 1) s = Equiv.freeStruct 48 call run s) ∧\n",
            "(∀ s, run Equiv.aesPrivDtor s = Equiv.freeField 8 Ext.av_free.call s) ∧\n",
            "(∀ s, call (k.fn_CloseFn .SlClose) s =\n      Equiv.closeAt 80 16 (t.at fuel) s) ∧\n",
            "(∀ s, call (k.fn_CloseFn .FiClose) s =\n      C.f_close (fuel + 1) s) ∧\n",
            "(∀ s, call (k.fn_CloseFn .CoClose) s =\n      \
             Equiv.closeEach 80 8 fuel (t.at fuel) s) :=\n  \
             ⟨_, _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩\n",
            // The port's side of each.
            "k.m.close inst h v = k.co.s_close inst h v := by\n",
            "theorem t.kid_sl (H : Type) (inst : k.host.Host H) (h : H) (v : k.m.Host)\n    \
             (w : k.sl.Priv) (hw : v.priv_ = k.m.Priv.Sl w) :\n",
            "    Equiv.EachLoop (fun h v => k.m.free inst h (some v)) (k.co.s_close_loop inst)\n",
            "    ∃ g : H → _, k.co.s_close inst h v = (k.co.s_close_loop inst w.parts h >>= g) ∧\n",
            // One struct, by the variant of its member.
            "\n  | Null =>\n",
            "\n  | SlClose =>\n",
            "\n  | FiClose =>\n",
            "      exact hr\n    exact Equiv.agree_mono",
            "(f_close H inst h names M (.obj b 0) v hrel' hb hown') (fuel + 1)))\n",
            "\n  | CoClose =>\n",
            "Equiv.wraps_agree (t.tree names) (t.member H inst names h_free contract_av_free) h\n",
        ],
    );
    // Every key of the templates has a value.
    assert!(
        !aux.contains("@M") && !aux.contains("@P") && !aux.contains("@V"),
        "{aux}"
    );
    holds(
        &aux,
        &["BUDGET\n/-- `frees` on one struct at one call more"],
    );
    // What it says of a world that goes on between calls.
    holds(
        &resolve(&marked, true),
        &[
            "(h_keeps : Equiv.Host.Seen.tallocFree sees inst.give_back)",
            "Equiv.Agree (fun _ m' y_ => Equiv.Freed M m' rs ∧ sees m'.world y_)",
            "Equiv.wraps_agree_w (t.tree names) (t.member H inst names h_free sees h_keeps contract_av_free) h\n",
        ],
    );
    let script = resolve(&steps.free_script("t", "s"), false);
    holds(
        &script,
        &[
            "cases v_s with\n",
            "rw [h_free]\n",
            "t.all H (Equiv.frees inst) names (Equiv.frees_ok inst) contract_av_free hw m ",
        ],
    );
    let c = closing();
    let (l, k) = c.keeper("C.a").unwrap();
    holds(
        &resolve(&steps.keeper_script("t", l, k, "s"), false),
        &[
            "Equiv.closeAt_agree",
            "(t.kid_sl H (Equiv.frees inst) h v_s w hw)) fun _ m' y hy =>",
        ],
    );
    let (l, k) = c.keeper("C.b").unwrap();
    holds(
        &resolve(&steps.keeper_script("t", l, k, "s"), false),
        &[
            "t.taken_co H (Equiv.frees inst) h v_s w hw\n",
            "(t.kids_co H (Equiv.frees inst)) rfl) fun _ m' y hy =>",
        ],
    );
}

#[test]
fn the_steps_take_only_what_a_statement_binds() {
    let bound = "/-- doc -/\ntheorem t (H : Type) (inst : k.host.Host H) (h : H) \
        (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (h_free : X) [Ext.av_free] \
        (contract_av_free : Equiv.Host.avFree Ext.av_free.call) :\n    Equiv.Equal R";
    let s = steps(LEAF).unwrap();
    assert_eq!(s.unbound(bound), None);
    let without = bound.replace("(contract_av_free : ", "(other : ");
    assert_eq!(s.unbound(&without).as_deref(), Some("contract_av_free"));
    // A leaf's theorem with a hypothesis the steps know nothing of.
    let more = LEAF.replace(" :\n    Equiv.Equal", " (h_more : X) :\n    Equiv.Equal");
    assert!(steps(&more).is_none());
    assert!(proof::takes("s") && !proof::takes("own"));
}

#[test]
fn an_array_is_kept_only_where_each_of_its_parts_fits() {
    let kept = |r: &Record, text: &str| {
        let defs = lean::parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect();
        let (c_of, addressed) = (BTreeMap::new(), BTreeSet::new());
        let port = Port {
            text,
            root: "k",
            defs: &defs,
            c_of: &c_of,
            addressed: &addressed,
        };
        array(r, &host_record(), "m.Host", &port, "k.co.s_close").is_some()
    };
    let good = concat_record("num_parts");
    assert!(kept(&good, PORT));
    for (i, field) in [
        field("parts", "ptr<ptr<struct other>>", 0),
        field("parts", "ptr<ptr<struct host>>", 8),
        field("pieces", "ptr<ptr<struct host>>", 0),
    ]
    .into_iter()
    .map(|f| (0, f))
    .chain([
        (1, field("num_parts", "long:i64", 8)),
        (1, field("num_others", "int:i32", 8)),
    ]) {
        let mut r = concat_record("num_parts");
        r.members[i] = field;
        assert!(!kept(&r, PORT), "{r:?}");
    }
    let mut bits = concat_record("num_parts");
    bits.members[1].bits = Some((0, 4));
    assert!(!kept(&bits, PORT));
    // The port's loop goes through the structs and gives back the world.
    for (old, new) in [
        (
            "IntoIter m.Host) (h : H) : Result H",
            "IntoIter m.Other) (h : H) : Result H",
        ),
        (
            "IntoIter m.Host) (h : H) : Result H",
            "IntoIter m.Host) (h : H) : Result Bool",
        ),
        (
            "IntoIter m.Host) (h : H)",
            "IntoIter m.Host) (h : H) (n : Std.I32)",
        ),
        ("def co.s_close_loop", "def co.s_other_loop"),
    ] {
        assert!(PORT.contains(old), "{old}");
        assert!(!kept(&good, &PORT.replacen(old, new, 1)), "{new}");
    }
}
