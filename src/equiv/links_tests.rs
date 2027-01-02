//! Tests of the linker: the value each binder of a callee gets.

#![expect(
    clippy::expect_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

use super::*;
use crate::equiv::lean;

const EXTERNALS: &str = "namespace S\n\n/-- C function `S_x_c.cb`. -/\nclass Ext.S_x_c_cb where\n  \
    call : Ptr → M I64\n\n/-- C function `cmp`. -/\nclass Ext.cmp where\n  call : Agg → M I32\n\n\
    /-- C function `strncasecmp`. -/\nclass Ext.strncasecmp where\n  call : Ptr → Ptr → U64 → M I32\n\n\
    /-- C function `fstat`. -/\nclass Ext.fstat where\n  call : I32 → Ptr → M I32\n\n\
    /-- C function `secure_getenv`. -/\nclass Ext.secure_getenv where\n  call : Ptr → M Ptr\n";

fn lib(root: &str, text: &str, externals: &str) -> Library {
    let defs = lean::parse(text)
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect();
    Library::new(root, defs, externals)
}

fn own() -> Library {
    lib(
        "S",
        "namespace S.S_x_c\n\n\
         def cb (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
         def size [Ext.fstat] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
         def top [Adjacency] [Ext.S_x_c_cb] [Ext.cmp] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
         def self_ [Ext.S_x_c_self_] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
         def libc [Ext.strncasecmp] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
         def lost [Ext.fstat] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
         def env [Ext.secure_getenv] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
         def uses_lost [Ext.S_x_c_lost] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
         end S.S_x_c\n",
        &format!(
            "{EXTERNALS}/-- C function `S_x_c.self_`. -/\nclass Ext.S_x_c_self_ where\n  call : Ptr → M I64\n\n\
             /-- C function `S_x_c.lost`. -/\nclass Ext.S_x_c_lost where\n  call : Ptr → M I64\n"
        ),
    )
}

fn other() -> Library {
    lib(
        "O",
        "namespace O.O.Bstr_c\n\n\
         def cmp [Ext.strncasecmp] (fuel : Nat) (a : Agg) : M I32 := do\n  pure 0\n\n\
         end O.O.Bstr_c\n",
        EXTERNALS,
    )
}

fn stated(name: &str) -> Result<Stated, String> {
    if name.rsplit('.').next() == Some("lost") {
        return Err("no template".to_owned());
    }
    Ok(Stated {
        binders: "(m : Achates.Mem) (s : Achates.Ptr)".to_owned(),
        statement: format!(
            "Equiv.Equal (fun r m' y => y = r) (fun fuel => {name} fuel s) m (r.f s)"
        ),
        c: name.to_owned(),
        rust: "r.f".to_owned(),
        label: format!("`{name}`"),
        relations: vec!["S.Rel_s".to_owned()],
    })
}

fn linker<'a>(own: &'a Library, other: &'a Library) -> Linker<'a> {
    Linker::new(own, Some(other), "r.misc".to_owned(), &stated)
}

#[test]
fn the_classes_and_binders_are_read() {
    let own = own();
    assert_eq!(own.classes.get("Ext.cmp").map(String::as_str), Some("cmp"));
    assert_eq!(
        own.classes.get("Ext.S_x_c_cb").map(String::as_str),
        Some("S_x_c.cb")
    );
    let top = own.defs.get("S.S_x_c.top").expect("top");
    assert_eq!(binders(top), ["Adjacency", "Ext.S_x_c_cb", "Ext.cmp"]);
}

#[test]
fn a_callee_with_a_definition_is_linked_and_its_libc_callee_assumed() {
    let (own, other) = (own(), other());
    let top = own.defs.get("S.S_x_c.top").expect("top");
    let l = linker(&own, &other).link(top).expect("linked");
    assert_eq!(
        l.head,
        "@S.S_x_c.top _ ⟨S.S_x_c.cb fuel⟩ ⟨O.O.Bstr_c.cmp fuel⟩"
    );
    assert!(l.adjacency);
    assert_eq!(l.emitted, ["S.S_x_c.cb", "O.O.Bstr_c.cmp"]);
    assert_eq!(
        l.binders,
        [
            "[O.Ext.strncasecmp]",
            "(contract_strncasecmp_o : Equiv.Contract.strncasecmp O.Ext.strncasecmp.call r.misc.clib.strncasecmp)"
        ]
    );
    assert_eq!(
        l.rust,
        [(
            "contract_strncasecmp_o".to_owned(),
            "r.misc.clib.strncasecmp".to_owned()
        )]
    );
    assert_eq!(
        l.libc,
        [(
            "contract_strncasecmp_o".to_owned(),
            "Equiv.Contract.strncasecmp".to_owned()
        )]
    );
    assert!(!l.stated);
}

#[test]
fn a_contract_that_names_the_ports_types_takes_them_from_its_crate() {
    let (own, other) = (own(), other());
    let libc = LIBC.iter().position(|l| l.c == "strtoll").expect("strtoll");
    let mut out = Linked::default();
    let leaf = Leaf::Libc {
        class: "O.Ext.strtoll".to_owned(),
        binder: "Ext.strtoll".to_owned(),
        root: "O".to_owned(),
        libc,
    };
    linker(&own, &other)
        .assume(&leaf, &mut out)
        .expect("assumed");
    assert_eq!(
        out.binders[1],
        "(contract_strtoll_o : Equiv.Contract.strtoll r.misc.clib.Strtoll.value \
         r.misc.clib.Strtoll.consumed O.Ext.strtoll.call r.misc.clib.strtoll)"
    );
    assert_eq!(
        out.libc,
        [(
            "contract_strtoll_o".to_owned(),
            "Equiv.Contract.strtoll".to_owned()
        )]
    );
}

#[test]
fn a_contract_with_a_clause_gives_it_a_hypothesis_of_its_own() {
    let (own, other) = (own(), other());
    let libc = LIBC
        .iter()
        .position(|l| l.c == "vsnprintf")
        .expect("vsnprintf");
    let mut out = Linked::default();
    let leaf = Leaf::Libc {
        class: "O.Ext.vsnprintf".to_owned(),
        binder: "Ext.vsnprintf".to_owned(),
        root: "O".to_owned(),
        libc,
    };
    linker(&own, &other)
        .assume(&leaf, &mut out)
        .expect("assumed");
    assert_eq!(
        out.binders.get(2).map(String::as_str),
        Some("(contract_vsnprintf_o_va : Equiv.Contract.vaKept O.Ext.vsnprintf.call)")
    );
    assert_eq!(out.contracts.len(), 2);
    // Only the main contract is a step of the contract tier.
    assert_eq!(
        out.libc,
        [(
            "contract_vsnprintf_o".to_owned(),
            "Equiv.Contract.vsnprintf".to_owned()
        )]
    );
}

#[test]
fn a_contract_with_no_model_of_the_ports_takes_only_the_c_callee() {
    // `ta_asprintf`'s contract says what the callee writes, in terms of
    // its own arguments: the port has no function that stands for it.
    let (own, other) = (own(), other());
    let libc = LIBC
        .iter()
        .position(|l| l.c == "ta_asprintf")
        .expect("ta_asprintf");
    assert!(LIBC.get(libc).is_some_and(|l| l.rust.is_none()));
    let mut out = Linked::default();
    let leaf = Leaf::Libc {
        class: "O.Ext.ta_asprintf".to_owned(),
        binder: "Ext.ta_asprintf".to_owned(),
        root: "O".to_owned(),
        libc,
    };
    // A translation that has no function at all does not stop it.
    let none = |_: &str| false;
    linker(&own, &other)
        .with_rust(&none, "r")
        .assume(&leaf, &mut out)
        .expect("assumed");
    assert_eq!(
        out.binders,
        [
            "[O.Ext.ta_asprintf]",
            "(contract_ta_asprintf_o : Equiv.Contract.taAsprintf O.Ext.ta_asprintf.call)"
        ]
    );
    assert_eq!(
        out.libc,
        [(
            "contract_ta_asprintf_o".to_owned(),
            "Equiv.Contract.taAsprintf".to_owned()
        )]
    );
    // No function of the port's is left folded for it.
    assert!(out.rust.is_empty());
}

#[test]
fn a_recursion_or_a_callee_without_values_gets_its_own_contract() {
    let (own, other) = (own(), other());
    let l = linker(&own, &other);
    let me = own.defs.get("S.S_x_c.self_").expect("self_");
    let linked = l.link(me).expect("linked");
    assert_eq!(linked.head, "S.S_x_c.self_");
    assert_eq!(
        linked.binders,
        [
            "[S.Ext.S_x_c_self_]",
            "(contract_S_x_c_self_ : ∀ (m : Achates.Mem) (s : Achates.Ptr), Equiv.Equal (fun r m' y => y = r) \
             (fun _ => S.Ext.S_x_c_self_.call s) m (r.f s))"
        ]
    );
    assert_eq!(linked.contracts.len(), 1);
    assert!(linked.stated && linked.libc.is_empty());
    assert_eq!(linked.relations, ["S.Rel_s"]);
    let libc = own.defs.get("S.S_x_c.libc").expect("libc");
    assert!(l.link(libc).expect("libc").binders[1].starts_with("(contract_strncasecmp : "));
}

#[test]
fn a_callee_left_a_parameter_without_a_statement_is_named() {
    let (own, other) = (own(), other());
    let uses = own.defs.get("S.S_x_c.uses_lost").expect("uses_lost");
    assert_eq!(
        linker(&own, &other).link(uses).map(|l| l.head),
        Err("a callee left a parameter has no contract (S.S_x_c.lost: no template)".to_owned())
    );
}

#[test]
fn a_callee_with_neither_is_named() {
    let (own, other) = (own(), other());
    let env = own.defs.get("S.S_x_c.env").expect("env");
    assert_eq!(
        linker(&own, &other).link(env).map(|l| l.head),
        Err("callees with neither a definition nor a contract (secure_getenv)".to_owned())
    );
    // A callee of the outside world, for a Rust side without it.
    let size = own.defs.get("S.S_x_c.size").expect("size");
    assert_eq!(
        linker(&own, &other).link(size).map(|l| l.head),
        Err(
            "the port calls fstat through its outside world, which the Rust side does not take"
                .to_owned()
        )
    );
}

#[test]
fn a_callee_of_the_outside_world_takes_its_contract() {
    let (own, other) = (own(), other());
    let size = own.defs.get("S.S_x_c.size").expect("size");
    let reached = BTreeSet::from(["fstat".to_owned()]);
    let l = linker(&own, &other)
        .in_world(Some(reached))
        .link(size)
        .expect("linked");
    assert_eq!(l.head, "S.S_x_c.size");
    assert_eq!(
        l.binders,
        [
            "[S.Ext.fstat]",
            "(contract_fstat : Equiv.Host.fstat S.Ext.fstat.call inst.fstat)"
        ]
    );
    assert_eq!(
        l.host,
        [("contract_fstat".to_owned(), "Equiv.Host.fstat".to_owned())]
    );
    assert!(!l.names);
    assert!(l.contracts[0].starts_with(
        "`fstat` (the outside world, `contract_fstat`, `Equiv.Host.fstat`) returns 0"
    ));
}

#[test]
fn a_callee_the_port_splits_takes_the_contracts_of_the_methods_reached() {
    let host = |c: &str| HOST.iter().find(|h| h.c == c).expect(c);
    let set = BTreeSet::from(["lseek_set".to_owned()]);
    let mut one = Linked::default();
    assume::host(
        host("lseek"),
        "S.Ext.lseek",
        "S",
        "contract_lseek",
        Some(&set),
        &mut one,
    );
    assert_eq!(
        one.binders,
        [
            "[S.Ext.lseek]",
            "(contract_lseek_lseek_set : Equiv.Host.lseekSet S.Ext.lseek.call inst.lseek_set)"
        ]
    );
    assert_eq!(one.contracts.len(), 1);
    // No method of the callee reached: every contract.
    let mut all = Linked::default();
    let none = BTreeSet::new();
    assume::host(
        host("lseek"),
        "S.Ext.lseek",
        "S",
        "contract_lseek",
        Some(&none),
        &mut all,
    );
    assert_eq!(all.host.len(), 2);
    // Contracts that take the world's names share one binder.
    let mut named = Linked::default();
    for c in ["avio_seek", "avio_size"] {
        assume::host(
            host(c),
            &format!("S.Ext.{c}"),
            "S",
            &format!("contract_{c}"),
            None,
            &mut named,
        );
    }
    assert!(named.names);
    assert_eq!(
        named.binders.iter().filter(|b| *b == NAMES_BINDER).count(),
        1
    );
    assert!(
        named.binders.contains(
            &"(contract_avio_seek : Equiv.Host.avioSeek names S.Ext.avio_seek.call inst.avio_seek)"
                .to_owned()
        )
    );
}

#[test]
fn a_contract_takes_the_objects_of_the_emitted_c_it_names() {
    let host = HOST
        .iter()
        .find(|h| h.c == "mp_get_config_group")
        .expect("mp_get_config_group");
    let set = BTreeSet::from(["get_stream_opts".to_owned()]);
    let mut one = Linked::default();
    assume::host(
        host,
        "S.Ext.mp_get_config_group",
        "S",
        "contract_mp_get_config_group",
        Some(&set),
        &mut one,
    );
    assert_eq!(
        one.binders,
        [
            "[S.Ext.mp_get_config_group]",
            NAMES_BINDER,
            "(contract_mp_get_config_group_get_stream_opts : Equiv.Host.configMade \
             S.Statics.g_stream_conf names S.Ext.mp_get_config_group.call inst.get_stream_opts)"
        ]
    );
}

#[test]
fn a_libc_contract_needs_the_ports_model_in_the_translation() {
    let (own, other) = (own(), other());
    let d = own.defs.get("S.S_x_c.libc").expect("libc");
    let none = |_: &str| false;
    let err = linker(&own, &other)
        .with_rust(&none, "r")
        .link(d)
        .expect_err("no model");
    assert!(
        err.contains("which this selection's translation does not have"),
        "{err}"
    );
    let all = |_: &str| true;
    assert!(linker(&own, &other).with_rust(&all, "r").link(d).is_ok());
}

#[test]
fn a_libc_function_with_two_contracts_takes_the_one_the_port_can_name() {
    let own = own();
    let class = "namespace O\n\n/-- C function `vsnprintf`. -/\nclass Ext.vsnprintf where\n  \
                 call : Ptr → U64 → Ptr → VaList → M I32\n";
    let other = lib("O", "", class);
    let of_name: Vec<&libc::Libc> = LIBC.iter().filter(|l| l.c == "vsnprintf").collect();
    assert_eq!(of_name.len(), 2);
    let model = of_name.iter().find_map(|l| l.rust).expect("the port's own");
    // Where the translation has the port's model, the contract is by it;
    // where not, it says what the C function does alone.
    let (all, none) = (|_: &str| true, |_: &str| false);
    let taken = |has: &dyn Fn(&str) -> bool| match linker(&own, &other)
        .with_rust(has, "r")
        .value("Ext.vsnprintf", &other)
        .map(|v| v.leaves)
        .as_deref()
    {
        Ok([Leaf::Libc { libc, .. }]) => LIBC.get(*libc).and_then(|l| l.rust),
        _ => Some("no contract"),
    };
    assert_eq!(taken(&all), Some(model));
    assert_eq!(taken(&none), None);
}

#[test]
fn a_model_beside_the_misc_crate_is_named_in_the_crate_that_holds_it() {
    let model = |c: &str| {
        LIBC.iter()
            .find(|l| l.c == c)
            .and_then(|l| l.model("r.rmpv_misc"))
    };
    assert_eq!(model("av_gcd").as_deref(), Some("r.avutil.av_gcd"));
    let log2 = model("av_log2");
    assert_eq!(log2.as_deref(), Some("r.rmpv_misc.common.mp_log2"));
}

#[test]
fn every_contract_with_the_world_is_defined() {
    // The modules that define contracts with the world: `Host`, and those
    // only the theorems that take one of theirs import.
    const MODULES: [&str; 13] = [
        include_str!("../../equiv/Equiv/Host.lean"),
        include_str!("../../equiv/Equiv/NetHost.lean"),
        include_str!("../../equiv/Equiv/AvioOpen.lean"),
        include_str!("../../equiv/Equiv/AvioClose.lean"),
        include_str!("../../equiv/Equiv/Avio.lean"),
        include_str!("../../equiv/Equiv/AvOpt.lean"),
        include_str!("../../equiv/Equiv/AvioSeek.lean"),
        include_str!("../../equiv/Equiv/Entropy.lean"),
        include_str!("../../equiv/Equiv/Env.lean"),
        include_str!("../../equiv/Equiv/StrList.lean"),
        include_str!("../../equiv/Equiv/OpenHost.lean"),
        include_str!("../../equiv/Equiv/FileHost.lean"),
        include_str!("../../equiv/Equiv/MadeHost.lean"),
    ];
    for k in HOST.iter().chain(net::CALLS).flat_map(|h| h.contracts) {
        let short = k.def.strip_prefix("Equiv.Host.").expect(k.def);
        assert!(
            ["", "Host."].iter().any(|ns| {
                let def = format!("\ndef {ns}{short} ");
                MODULES.iter().any(|m| m.contains(&def))
            }),
            "no `{}` in the modules of the world's contracts",
            k.def
        );
    }
}

#[test]
fn the_statement_takes_the_values_and_lists_the_contracts() {
    let text = "/-- `S.f` and `r.f`. Shape: x. -/\ntheorem f (m : Achates.Mem) :\n    Equiv.Equal (fun r m' y => y = r)\n      \
                (fun fuel => S.f fuel s) m\n      (r.f) := by\n  TACTIC\n";
    let l = Linked {
        head: "@S.f ⟨g fuel⟩".to_owned(),
        binders: vec!["[S.Ext.h]".to_owned(), "(contract_h : P)".to_owned()],
        contracts: vec!["`h` holds".to_owned()],
        rust: vec![],
        emitted: vec!["g".to_owned()],
        ..Linked::default()
    };
    let out = apply(text, "S.f", &l);
    assert!(out.contains("(fun fuel => @S.f ⟨g fuel⟩ fuel s) m"));
    assert!(out.contains("theorem f (m : Achates.Mem) [S.Ext.h] (contract_h : P) :\n"));
    assert!(out.starts_with(
        "/-- `S.f` and `r.f`. Shape: x.\nCallees given their emitted definitions: `g`.\n\
         Assumed, each a hypothesis `contract_..`:\n* `h` holds -/\ntheorem"
    ));
    // A statement that binds the world's names (a handle's backend)
    // keeps them, and the contracts that take them share them.
    let named = text.replace(
        "(m : Achates.Mem)",
        &format!("{NAMES_BINDER} (m : Achates.Mem)"),
    );
    let l = Linked {
        binders: vec![
            "[S.Ext.h]".to_owned(),
            NAMES_BINDER.to_owned(),
            "(contract_h : P names)".to_owned(),
        ],
        ..l
    };
    let out = apply(&named, "S.f", &l);
    assert_eq!(out.matches(NAMES_BINDER).count(), 1, "{out}");
    assert!(out.contains("(m : Achates.Mem) [S.Ext.h] (contract_h : P names) :\n"));
}

#[test]
fn another_selections_definition_that_reads_its_static_objects_is_not_linked() {
    let own = own();
    let reads = lib(
        "O",
        "namespace O.Statics\n\ndef str_1 : Ptr := .obj 1 0\n\nend O.Statics\n\n\
         namespace O.O.Bstr_c\n\n\
         def find (fuel : Nat) (a : Agg) : M I32 := do\n  let t ← O.Bstr_c.look fuel a Statics.str_1\n  pure t\n\n\
         def look (fuel : Nat) (a : Agg) (p : Ptr) : M I32 := do\n  pure 0\n\n\
         def cmp (fuel : Nat) (a : Agg) : M I32 := do\n  let t ← O.Bstr_c.find fuel a\n  pure t\n\n\
         end O.O.Bstr_c\n",
        EXTERNALS,
    );
    let top = own.defs.get("S.S_x_c.top").expect("top");
    let why = linker(&own, &reads).link(top).expect_err("refused");
    assert_eq!(
        why,
        "`cmp`, as the O selection emits it, reads that selection's static object \
         `O.Statics.str_1`, which is not in this selection's memory"
    );
    // Without the read, it is linked as before.
    let clean = lib(
        "O",
        "namespace O.Statics\n\ndef str_1 : Ptr := .obj 1 0\n\nend O.Statics\n\n\
         namespace O.O.Bstr_c\n\n\
         def cmp (fuel : Nat) (a : Agg) : M I32 := do\n  pure 0\n\n\
         end O.O.Bstr_c\n",
        EXTERNALS,
    );
    assert!(linker(&own, &clean).link(top).is_ok());
}

#[test]
fn an_unusable_definition_is_named_for_its_callee_before_its_static_objects() {
    let own = own();
    let reads = lib(
        "O",
        "namespace O.Statics\n\ndef str_1 : Ptr := .obj 1 0\n\nend O.Statics\n\n\
         namespace O.O.Bstr_c\n\n\
         def cmp [Ext.nowhere] (fuel : Nat) (a : Agg) : M I32 := do\n  let t ← O.Bstr_c.look fuel a Statics.str_1\n  pure t\n\n\
         def look (fuel : Nat) (a : Agg) (p : Ptr) : M I32 := do\n  pure 0\n\n\
         end O.O.Bstr_c\n",
        &format!(
            "{EXTERNALS}/-- C function `nowhere`. -/\nclass Ext.nowhere where\n  call : M I32\n"
        ),
    );
    let top = own.defs.get("S.S_x_c.top").expect("top");
    let why = linker(&own, &reads).link(top).expect_err("refused");
    assert_eq!(
        why,
        "callees with neither a definition nor a contract (cmp)"
    );
}

#[test]
fn this_selections_own_static_objects_are_read_as_before() {
    let own = lib(
        "S",
        "namespace S.Statics\n\ndef str_1 : Ptr := .obj 1 0\n\nend S.Statics\n\n\
         namespace S.S_x_c\n\n\
         def cb (fuel : Nat) (s : Ptr) : M I64 := do\n  let t ← S.S_x_c.top fuel Statics.str_1\n  pure 0\n\n\
         def top [Ext.S_x_c_cb] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
         end S.S_x_c\n",
        EXTERNALS,
    );
    let top = own.defs.get("S.S_x_c.top").expect("top");
    assert!(linker(&own, &other()).link(top).is_ok());
}

#[test]
fn a_callee_the_statement_gives_a_term_is_that_term() {
    let (own, other) = (own(), other());
    let top = own.defs.get("S.S_x_c.top").expect("top");
    let head = |given: &'static [Terms]| {
        let l = linker(&own, &other)
            .with_whole(Some(given), BTreeSet::new())
            .link(top);
        let l = l.expect("linked");
        (l.head.clone(), l.emitted.clone(), l.binders.join(" "))
    };
    // A binder of the statement's own: the callee's definition is not used.
    let (c, emitted, _) = head(&[&[("S_x_c.cb", "c1 .Cb")]]);
    assert_eq!(c, "@S.S_x_c.top _ ⟨c1 .Cb fuel⟩ ⟨O.O.Bstr_c.cmp fuel⟩");
    assert_eq!(emitted, ["O.O.Bstr_c.cmp"]);
    // One the statement says nothing of is any function of its type.
    let (c, emitted, binders) = head(&[&[("S_x_c.cb", "_")]]);
    assert_eq!(c, "@S.S_x_c.top _ _ ⟨O.O.Bstr_c.cmp fuel⟩");
    assert_eq!(emitted, ["O.O.Bstr_c.cmp"]);
    assert!(binders.contains("[S.Ext.S_x_c_cb]"), "{binders}");
}

#[test]
fn a_term_of_the_library_takes_the_contracts_of_what_it_stands_for() {
    let (own, other) = (own(), other());
    let top = own.defs.get("S.S_x_c.top").expect("top");
    let given: &'static [Terms] = &[&[("cmp", "Equiv.fns .Cmp")]];
    let l = linker(&own, &other)
        .with_whole(Some(given), BTreeSet::new())
        .link(top);
    let l = l.expect("linked");
    assert_eq!(
        l.head,
        "@S.S_x_c.top _ ⟨S.S_x_c.cb fuel⟩ ⟨Equiv.fns .Cmp fuel⟩"
    );
    let contracts: Vec<&str> = l.libc.iter().map(|(_, def)| def.as_str()).collect();
    assert_eq!(contracts, ["Equiv.Contract.strncasecmp"]);
}

#[test]
fn a_statement_on_the_c_sides_own_run_names_it_with_its_values() {
    let text = "/-- `S.f` and `r.f`. Shape: x. -/\ntheorem f (m : Achates.Mem) \
                (h_alloc : Equiv.AsksRoom (fun fuel => S.f fuel s) m) :\n    \
                Equiv.Equal (fun r m' y => y = r)\n      (fun fuel => S.f fuel s) m\n      \
                (r.f) := by\n  TACTIC\n";
    let l = Linked {
        head: "@S.f ⟨g fuel⟩".to_owned(),
        binders: vec!["(contract_h : P)".to_owned()],
        ..Linked::default()
    };
    let out = apply(text, "S.f", &l);
    assert_eq!(
        out.matches("(fun fuel => @S.f ⟨g fuel⟩ fuel s) m").count(),
        2
    );
    // The contracts come first: the run is of the function they speak of.
    assert!(out.contains("(m : Achates.Mem) (contract_h : P) (h_alloc : "));
}

#[test]
fn a_contract_of_a_sort_names_the_comparison_the_body_gives() {
    let (own, other) = (own(), other());
    let libc = LIBC.iter().position(|l| l.c == "qsort").expect("qsort");
    let leaf = Leaf::Libc {
        class: "O.Ext.qsort".to_owned(),
        binder: "Ext.qsort".to_owned(),
        root: "O".to_owned(),
        libc,
    };
    let body = "  Ext.qsort.call t3 n (8 : U64) (Ptr.fn \"O.List_c.by_age\")\n  f (Ptr.fn \"x\")";
    let mut out = Linked::default();
    linker(&own, &other)
        .of_body(body)
        .assume(&leaf, &mut out)
        .expect("assumed");
    assert_eq!(
        out.binders[1],
        "(contract_qsort_o : Equiv.Contract.qsort \"O.List_c.by_age\" O.O.List_c.by_age \
         O.Ext.qsort.call r.clib.qsort)"
    );
    // A pointer the body computes names no function.
    let mut none = Linked::default();
    let why = linker(&own, &other)
        .of_body("  Ext.qsort.call t3 n (8 : U64) t9")
        .assume(&leaf, &mut none);
    assert_eq!(
        why,
        Err("no function's name is given to `qsort`".to_owned())
    );
}
