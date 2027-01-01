//! Calls through a struct's function pointers: which backend each one
//! may reach, as a hypothesis of the theorems whose C side makes one, and
//! the steps those proofs start with.
//!
//! A C function that calls `s->get_size(s)` reaches whichever backend's
//! function the member holds, and its port matches on the enum the
//! member's map of function pointers takes (`fn_<Enum>`). The theorem
//! holds where each variant runs on its own backend: `Backends_<tag>_<field>`
//! says so, one implication for each variant whose backend has a predicate
//! (`Backend_<stem>`), and `False` for a variant whose C function calls
//! through a pointer to a function the selection does not know
//! (`stream_cb.c`'s, which call the client's callbacks: the C side stops
//! there, the port calls the callback). The proof then takes each callee's
//! own theorem as the step at its call (`Equiv.Dispatch`), stated and
//! proved in the caller's script, instead of unfolding the callee.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::links::NAMES_BINDER;
use super::shape::BackendArg;
use super::structs::Relation;
use super::world::Takes;

/// What the emitted C says where it calls through a pointer to a function
/// the selection does not know.
pub(crate) const UNKNOWN_CALL: &str =
    "call through a pointer to a function the selection does not know";

/// `body` calls through a pointer to a function the selection does not
/// know at all: a `match` on the pointer with no arm for one it knows,
/// whose last arm calls the class of calls through a pointer of its C type
/// (`Ext.«long(*)(void*)».call`), or stops (a call through a member of
/// [`Member`] has an arm for each variant, and reaches its last arm only on
/// a pointer the relation rules out).
pub(crate) fn calls_unknown(body: &str) -> bool {
    let classes = body.match_indices("».call ").filter_map(|(i, _)| {
        let before = body.get(..i)?;
        let class = before.get(before.rfind('«')?..)?;
        class.contains("(*)").then_some(i)
    });
    let stops = body.match_indices(UNKNOWN_CALL).map(|(i, _)| i);
    stops
        .chain(classes)
        .collect::<Vec<_>>()
        .into_iter()
        .any(|i| {
            let before = body.get(..i).unwrap_or_default();
            let start = before.rfind("(match ").unwrap_or(0);
            !before
                .get(start..)
                .unwrap_or_default()
                .contains("| Ptr.fn \"")
        })
}

/// The module of the steps, which a proof through a function pointer
/// imports, and its file in the Lake directory.
pub(crate) const MODULE: &str = "Equiv.Dispatch";
pub(crate) const MODULE_FILE: &str = "Equiv/Dispatch.lean";

/// What the selection knows of the C function a variant stands for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Target {
    /// Its Lean name.
    pub(crate) lean: String,
    /// The stem of its file, which is the port's module of its backend.
    pub(crate) stem: String,
    /// It calls through a pointer to a function the selection does not
    /// know.
    pub(crate) unknown: bool,
}

/// A member of a struct that holds a pointer to a backend's function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Member {
    /// The full name of the struct's relation.
    pub(crate) rel: String,
    /// The Rust field the member's map takes.
    pub(crate) field: String,
    /// The full name of the predicate (`Backends_<tag>_<field>`).
    pub(crate) pred: String,
    /// The predicate takes the world's names first.
    pub(crate) names: bool,
    /// The C functions its variants stand for, as `Ptr.fn` names them.
    pub(crate) keys: Vec<String>,
    /// Each variant that stands for a C function, with the function as
    /// `Ptr.fn` names it.
    pub(crate) variants: Vec<(String, String)>,
    /// The Lean names of the C functions of the variants that run on a
    /// backend with a predicate: the callees whose theorems a proof takes.
    pub(crate) callees: Vec<String>,
    /// The backends' predicates and relations, which such a proof leaves
    /// folded, as the callees' theorems take them.
    pub(crate) folded: Vec<String>,
}

/// Each variant of a map of function pointers, with the C function it
/// stands for (none for `Null`).
fn variants(map: &str) -> Vec<(String, Option<String>)> {
    map.lines()
        .filter_map(|l| {
            let (v, target) = l.trim().strip_prefix("| .")?.split_once(" => ")?;
            let key = target
                .strip_prefix(".fn \"")
                .and_then(|k| k.strip_suffix('"'));
            Some((v.to_owned(), key.map(str::to_owned)))
        })
        .collect()
}

/// The Rust field a relation's text applies the map `map` to
/// (`(map v.field)`).
fn field_of<'a>(rel: &'a str, map: &str) -> Option<&'a str> {
    let head = format!("({map} v.");
    let at = rel.find(&head)? + head.len();
    rel.get(at..)?
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .next()
        .filter(|f| !f.is_empty())
}

/// The map of function pointers the relation `rel` applies to the Rust
/// field `field`, and the byte of the member that holds the pointer.
pub(crate) fn map_at(rel: &Relation, field: &str) -> Option<(String, u64)> {
    let map = rel
        .maps
        .keys()
        .find(|m| field_of(&rel.text, m) == Some(field))?;
    let (before, _) = rel.text.split_once(&format!("({map} v.{field})"))?;
    let (_, at) = before.rsplit_once("Equiv.FieldIs m p ")?;
    let byte = at.split_whitespace().next()?.parse().ok()?;
    Some((map.clone(), byte))
}

/// What the variants of one member say: the conjuncts of its predicate,
/// the C functions they stand for, the callees whose theorems a proof
/// takes, and whether a predicate among them takes the world's names.
#[derive(Default)]
struct Arms {
    conj: Vec<String>,
    keys: Vec<String>,
    variants: Vec<(String, String)>,
    callees: Vec<String>,
    names: bool,
}

/// The arms of the member `field`, whose map is `map`: for each variant
/// that stands for a C function that runs on one of `backends`, that its
/// predicate holds; for each that stands for a C function the selection
/// does not know, that the member never holds it.
fn arms(
    map: &str,
    field: &str,
    backends: &BTreeMap<String, BackendArg>,
    target: &dyn Fn(&str) -> Option<Target>,
) -> Arms {
    let mut a = Arms::default();
    for (v, key) in variants(map) {
        let Some(key) = key else { continue };
        let t = target(&key);
        a.variants.push((v.clone(), key.clone()));
        a.keys.push(key);
        let Some(t) = t else { continue };
        let held = format!("v.{field} = .{v}");
        // A client's registration is no state the dispatcher's statement
        // relates: its functions call the client's callbacks.
        let own = |b: &&BackendArg| b.takes != Some(Takes::Callbacks);
        if let Some(b) = backends.get(&t.stem).filter(own) {
            let named = b.takes == Some(Takes::Names);
            a.names |= named;
            let n = if named { " names" } else { "" };
            a.conj.push(format!("({held} → {}{n} m p v)", b.pred));
            a.callees.push(t.lean);
        } else if t.unknown {
            a.conj.push(format!("({held} → False)"));
        }
    }
    a
}

/// The text of the predicate `name` on the member `field` of the `tag`,
/// whose Rust struct is `rust`.
fn predicate(name: &str, tag: &str, field: &str, rust: &str, a: &Arms) -> String {
    let binder = if a.names {
        format!("{NAMES_BINDER}\n    ")
    } else {
        String::new()
    };
    format!(
        "/-- The function `{field}` of the {tag} at `p` stands for one that runs on\n\
         its own backend: for each variant of `v.{field}` whose C function runs on a\n\
         backend with a predicate, that predicate holds; and the member holds no\n\
         C function that calls through a pointer to a function the selection does\n\
         not know (a client's callback). -/\n\
         def {name} {binder}(m : Achates.Mem) (p : Achates.Ptr) (v : {rust}) : Prop :=\n  {}\n",
        a.conj.join(" ∧\n  ")
    )
}

/// The members of `rel`, whose Rust struct is `rust`, that hold pointers
/// to backends' functions, each with the text of its predicate; none for a
/// member whose variants it would say nothing of. `backends` are the
/// struct's, by the stem of their files; `target` resolves a C function
/// as `Ptr.fn` names it; `ns` is the namespace of the relations.
pub(crate) fn members(
    rel: &Relation,
    rust: &str,
    backends: &BTreeMap<String, BackendArg>,
    ns: &str,
    target: &dyn Fn(&str) -> Option<Target>,
) -> Vec<(Member, String)> {
    let tag = rel.name.strip_prefix("Rel_").unwrap_or(&rel.name);
    let folded: Vec<String> = backends
        .values()
        .flat_map(|b| std::iter::once(b.pred.clone()).chain(b.rel.clone()))
        .collect();
    let mut out = Vec::new();
    for (map, text) in &rel.maps {
        let Some(field) = field_of(&rel.text, map) else {
            continue;
        };
        let a = arms(text, field, backends, target);
        if a.conj.is_empty() {
            continue;
        }
        let name = format!("Backends_{tag}_{field}");
        let text = predicate(&name, tag, field, rust, &a);
        let member = Member {
            rel: format!("{ns}.{}", rel.name),
            field: field.to_owned(),
            pred: format!("{ns}.{name}"),
            names: a.names,
            keys: a.keys,
            variants: a.variants,
            callees: a.callees,
            folded: folded.clone(),
        };
        out.push((member, text));
    }
    out
}

/// The members whose C functions one of `bodies` calls through the
/// pointer: a `match` arm on one of them (`| Ptr.fn "<key>" =>`).
pub(crate) fn dispatched<'a>(members: &'a [Member], bodies: &[&str]) -> Vec<&'a Member> {
    members
        .iter()
        .filter(|d| {
            d.keys.iter().any(|k| {
                let arm = format!("| Ptr.fn \"{k}\" =>");
                bodies.iter().any(|b| b.contains(&arm))
            })
        })
        .collect()
}

/// Adds to the statement `text`, after the relation of each struct
/// argument of a member's relation, the hypothesis that it runs on the
/// backends the member's functions stand for (`h_<n>_backends_<field>`),
/// unless the argument runs on one backend already (`h_<n>_backend`); and
/// the world's names before the memory, where a predicate takes them and
/// the statement does not yet. Returns each predicate it used, with what
/// it says in words.
pub(crate) fn require(text: &mut String, members: &[&Member]) -> Vec<(String, String)> {
    let mut used = Vec::new();
    for d in members {
        let before = used.len();
        let head = format!(" : {} m ", d.rel);
        let mut from = 0;
        while let Some(i) = text
            .get(from..)
            .and_then(|t| t.find(&head))
            .map(|i| i + from)
        {
            from = i + head.len();
            let Some(start) = text.get(..i).and_then(|t| t.rfind("(h_")) else {
                continue;
            };
            let Some(n) = text.get(start + 3..i).map(str::to_owned) else {
                continue;
            };
            let binder = format!("(h_{n} : {} m {n} v_{n})", d.rel);
            let own = format!("(h_{n}_backend : ");
            if text.get(start..start + binder.len()) != Some(binder.as_str()) || text.contains(&own)
            {
                continue;
            }
            let names = if d.names { " names" } else { "" };
            let hyp = format!(
                " (h_{n}_backends_{} : {}{names} m {n} v_{n})",
                d.field, d.pred
            );
            text.insert_str(start + binder.len(), &hyp);
            from = start + binder.len() + hyp.len();
            used.push((
                d.pred.clone(),
                format!(
                    "the function `{}` of `{n}` stands for one that runs on its own backend, \
                     as `{}` says, and for no client's callback",
                    d.field, d.pred
                ),
            ));
        }
        if d.names && used.len() > before && !text.contains(NAMES_BINDER) {
            let named = format!("{NAMES_BINDER} (m : Achates.Mem)");
            *text = text.replacen("(m : Achates.Mem)", &named, 1);
        }
    }
    used
}

/// The theorem `name`, as its generated statement `text` states it with
/// every binder, as a hypothesis `h_<name>` of a caller's script, proved
/// there by `tactic`; [`super::prove`] then moves it out into a theorem
/// of its own.
pub(crate) fn have(name: &str, text: &str, tactic: &str) -> Option<String> {
    let after = text.split_once(&format!("theorem {name} "))?.1;
    let (binders, after) = after.split_once(" :\n")?;
    let (statement, _) = after.split_once(" := by\n")?;
    let flat = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut s = format!(
        "have h_{name} {} : {} := by\n",
        flat(binders),
        flat(statement)
    );
    for l in tactic.lines() {
        let _ = writeln!(s, "  {l}");
    }
    Some(s)
}

/// The steps a proof through a function pointer starts with: the callees'
/// theorems (`haves`), the relations kept whole and the callees' theorems
/// kept out of the tier's rewriting (`keep_rels`), and the recursive
/// definitions the port reaches before any callee, each unfolded once
/// where it is in sight (`once`, in the order the port reaches them).
pub(crate) fn prelude(haves: &[String], once: &[String]) -> String {
    let mut s: String = haves.concat();
    s.push_str("keep_rels");
    for d in once {
        let _ = write!(s, "\ntry unfold {d}");
    }
    s
}

#[cfg(test)]
#[expect(
    clippy::panic,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    const MAP: &str = "def fn_k_GetFn : k.GetFn → Achates.Ptr\n  | .Null => .null\n  \
        | .A => .fn \"S.A_c.get\"\n  | .B => .fn \"S.B_c.get\"\n  | .C => .fn \"S.C_c.get\"\n  \
        | .D => .fn \"S.D_c.get\"\n";

    fn backend(pred: &str, rel: Option<&str>) -> BackendArg {
        BackendArg {
            pred: pred.to_owned(),
            rel: rel.map(str::to_owned),
            takes: rel.is_none().then_some(Takes::Names),
            field: "priv_".to_owned(),
            variant: "backend.Priv.A".to_owned(),
            matchers: Vec::new(),
        }
    }

    fn relation() -> Relation {
        Relation {
            name: "Rel_s".to_owned(),
            apart: "Apart_s".to_owned(),
            own: None,
            text: "def Rel_s .. := Equiv.FieldIs m p 32 Achates.Ptr (fn_k_GetFn v.get) ∧ .."
                .to_owned(),
            maps: BTreeMap::from([("fn_k_GetFn".to_owned(), MAP.to_owned())]),
            size: 64,
        }
    }

    fn target(key: &str) -> Option<Target> {
        let (stem, unknown) = match key {
            "S.A_c.get" => ("a", false),
            "S.B_c.get" => ("b", true),
            "S.C_c.get" => ("c", false),
            _ => return None,
        };
        Some(Target {
            lean: format!("S.{key}"),
            stem: stem.to_owned(),
            unknown,
        })
    }

    #[test]
    fn a_member_says_which_backend_each_variant_runs_on() {
        let backends = BTreeMap::from([
            ("a".to_owned(), backend("N.Backend_a", Some("N.Rel_priv_a"))),
            ("c".to_owned(), backend("N.Backend_c", None)),
        ]);
        let made = members(&relation(), "k.S", &backends, "N", &target);
        let [(m, text)] = made.as_slice() else {
            panic!("one member: {made:?}");
        };
        assert_eq!(m.pred, "N.Backends_s_get");
        assert_eq!(m.rel, "N.Rel_s");
        assert!(m.names);
        assert_eq!(m.keys.len(), 4);
        assert_eq!(m.callees, ["S.S.A_c.get", "S.S.C_c.get"]);
        assert_eq!(m.folded, ["N.Backend_a", "N.Rel_priv_a", "N.Backend_c"]);
        // A backend with a predicate, one that calls what the selection
        // does not know, one the selection has no function of (`D`).
        assert!(text.contains(&format!(
            "def Backends_s_get {NAMES_BINDER}\n    (m : Achates.Mem)"
        )));
        assert!(text.contains("(v.get = .A → N.Backend_a m p v) ∧\n  (v.get = .B → False) ∧\n  (v.get = .C → N.Backend_c names m p v)\n"));
        assert!(!text.contains(".D"));
        // Nothing to say of any variant: no predicate.
        assert!(members(&relation(), "k.S", &BTreeMap::new(), "N", &|_| None).is_empty());
        let mut other = relation();
        other.text = "def Rel_s .. := True".to_owned();
        assert!(members(&other, "k.S", &backends, "N", &target).is_empty());
    }

    #[test]
    fn a_call_through_a_pointer_no_arm_knows_is_unknown() {
        let unknown = format!(
            "(match t4 with\n  | Ptr.null => ub \"null\"\n  | _ => unsupported \"{UNKNOWN_CALL}\")"
        );
        let known = format!(
            "(match t4 with\n  | Ptr.fn \"S.f\" => S.f\n  | _ => unsupported \"{UNKNOWN_CALL}\")"
        );
        assert!(calls_unknown(&unknown));
        assert!(!calls_unknown(&known));
        assert!(calls_unknown(&format!("{known}\n{unknown}")));
        assert!(!calls_unknown("return 0"));
        // The class of calls through a pointer of the C type, for a
        // function the selection does not define.
        let client = "(match t4 with\n  | Ptr.null => ub \"null\"\n  | _ => Ext.«long(*)(void*)».call t4 t5)";
        let member = "(match t4 with\n  | Ptr.fn \"S.f\" => S.f fuel t5\n  | _ => Ext.«long(*)(void*)».call t4 t5)";
        assert!(calls_unknown(client));
        assert!(!calls_unknown(member));
        assert!(!calls_unknown("Ext.«open».call t4 t5"));
    }

    #[test]
    fn a_dispatching_statement_takes_the_backends_of_each_struct_argument() {
        let backends = BTreeMap::from([("c".to_owned(), backend("N.Backend_c", None))]);
        let made = members(&relation(), "k.S", &backends, "N", &target);
        let ms: Vec<Member> = made.into_iter().map(|(m, _)| m).collect();
        let call = "  | Ptr.fn \"S.C_c.get\" => x";
        assert_eq!(
            dispatched(&ms, &["  Mem.store p (Ptr.fn \"S.C_c.get\")"]).len(),
            0
        );
        let used = dispatched(&ms, &[call]);
        assert_eq!(used.len(), 1);
        let mut text = "theorem f (m : Achates.Mem) (s : Achates.Ptr) (v_s : k.S) (h_s : N.Rel_s m s v_s) \
            (t : Achates.Ptr) (v_t : k.S) (h_t : N.Rel_s m t v_t) (h_t_backend : N.Backend_c names m t v_t) :\n"
            .to_owned();
        let why = require(&mut text, &used);
        assert_eq!(why.len(), 1, "{text}");
        assert!(text.starts_with(&format!("theorem f {NAMES_BINDER} (m : Achates.Mem)")));
        assert!(text.contains(
            "(h_s : N.Rel_s m s v_s) (h_s_backends_get : N.Backends_s_get names m s v_s) (t"
        ));
        assert!(!text.contains("h_t_backends"));
    }

    #[test]
    fn a_callee_theorem_is_stated_with_every_binder_and_proved_in_place() {
        let text = "/-- doc -/\ntheorem g (H : Type) (inst : k.Host H) (m : Achates.Mem) :\n    \
            Equiv.Equal (fun r m' y => R)\n      (fun fuel => C.g fuel) m\n      (k.g inst) := by\n  TACTIC\n";
        assert_eq!(
            have("g", text, "first\nsecond").as_deref(),
            Some(
                "have h_g (H : Type) (inst : k.Host H) (m : Achates.Mem) : Equiv.Equal (fun r m' y => R) \
                 (fun fuel => C.g fuel) m (k.g inst) := by\n  first\n  second\n"
            )
        );
        assert_eq!(have("h", text, "t"), None);
        assert_eq!(
            prelude(
                &["have h_g : P := by\n  t\n".to_owned()],
                &["k.f".to_owned(), "k.call".to_owned()]
            ),
            "have h_g : P := by\n  t\nkeep_rels\ntry unfold k.f\ntry unfold k.call"
        );
        assert_eq!(prelude(&[], &[]), "keep_rels");
    }

    #[test]
    fn each_struct_argument_of_a_relation_gets_its_own_hypothesis() {
        let backends = BTreeMap::from([("c".to_owned(), backend("N.Backend_c", None))]);
        let made = members(&relation(), "k.S", &backends, "N", &target);
        let ms: Vec<Member> = made.into_iter().map(|(m, _)| m).collect();
        let used = dispatched(&ms, &["  | Ptr.fn \"S.C_c.get\" => x"]);
        let arg =
            |n: &str| format!(" ({n} : Achates.Ptr) (v_{n} : k.S) (h_{n} : N.Rel_s m {n} v_{n})");
        let head = format!("theorem f {NAMES_BINDER} (m : Achates.Mem)");
        // A hypothesis that only names the relation is none of an argument.
        let other = " (h_x : N.Rel_s m y v_y)";
        let mut text = format!("{head}{other}{}{} :", arg("s"), arg("t"));
        let words: Vec<String> = require(&mut text, &used)
            .into_iter()
            .map(|(_, w)| w)
            .collect();
        let more = |n: &str| format!(" (h_{n}_backends_get : N.Backends_s_get names m {n} v_{n})");
        let want = format!(
            "{head}{other}{}{}{}{} :",
            arg("s"),
            more("s"),
            arg("t"),
            more("t")
        );
        assert_eq!(text, want);
        assert!(matches!(words.as_slice(), [a, b] if a.contains("`s`") && b.contains("`t`")));
        // No struct argument: the statement needs no names of the world either.
        let mut none = "theorem f (m : Achates.Mem) :".to_owned();
        assert!(require(&mut none, &used).is_empty());
        assert_eq!(none, "theorem f (m : Achates.Mem) :");
    }

    #[test]
    fn every_struct_argument_gets_its_backends_and_only_a_predicate_with_names_the_names() {
        let member = |names| Member {
            rel: "N.Rel_s".to_owned(),
            field: "get".to_owned(),
            pred: "N.Backends_s_get".to_owned(),
            names,
            keys: Vec::new(),
            variants: Vec::new(),
            callees: Vec::new(),
            folded: Vec::new(),
        };
        let of = |names, binders: &str| {
            let mut text = format!("theorem f (m : Achates.Mem) {binders} :\n");
            let used = require(&mut text, &[&member(names)]).len();
            (used, text)
        };
        let two = "(h_s : N.Rel_s m s v_s) (h_t : N.Rel_s m t v_t)";
        assert_eq!(
            of(false, two),
            (
                2,
                "theorem f (m : Achates.Mem) (h_s : N.Rel_s m s v_s) \
                 (h_s_backends_get : N.Backends_s_get m s v_s) (h_t : N.Rel_s m t v_t) \
                 (h_t_backends_get : N.Backends_s_get m t v_t) :\n"
                    .to_owned()
            )
        );
        let (used, text) = of(true, two);
        assert_eq!(used, 2);
        assert_eq!(text.matches(NAMES_BINDER).count(), 1, "{text}");
        // No struct argument of this relation: the statement stays.
        let other = "(h_s : N.Rel_r m s v_s)";
        assert_eq!(
            of(true, other),
            (0, format!("theorem f (m : Achates.Mem) {other} :\n"))
        );
    }
}
