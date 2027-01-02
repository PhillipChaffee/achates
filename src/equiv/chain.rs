//! A struct whose backend wraps another struct of its kind, and the cycle
//! of calls that makes.
//!
//! `stream_aes_ctr.c` and `stream_slice.c` keep an inner `struct stream` in
//! their `struct priv` and answer `get_size` by calling `stream_get_size` on
//! it, which calls them back through the outer stream's `get_size` member.
//! Their files come after `stream.c`, so the emitted C takes them as
//! parameters of `stream_get_size` (a recursion across files), which a
//! theorem could only assume, as a contract that states their own theorems.
//! The generator closes the cycle instead, for a dispatcher whose only
//! argument is the struct and a wrapping backend that calls it on the inner
//! struct ([`Cycle`]):
//!
//! * `<theorem>.cyc n` gives each parameter of the cycle the emitted
//!   definition of its C function, whose own parameters of the cycle are
//!   `<theorem>.cyc` at `n - 1`: the C program's recursion, `n` calls deep
//!   (none at `0`, which fails out of fuel, as every emitted function does);
//! * `Chain_<dispatcher>`, with the relations, says what the struct and each
//!   struct it wraps hold, link by link, and lists their bytes: what the
//!   calls may write;
//! * a step for each kind of link (`chain_leaf`: a struct that wraps none,
//!   proved as the dispatcher's own theorem was; `chain_<stem>`: one that
//!   wraps another) and the induction over the chain (`chain`) give the
//!   dispatcher on every chain, at any fuel no less than its length;
//! * the dispatcher's theorem and each wrapping backend's then follow from
//!   `chain`, in the file of each, which states and proves the steps under
//!   its own name, as a caller states its callees' theorems.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::dispatch::Member;
use super::links::{Linked, NAMES_BINDER};
use super::seen;
use super::structs::{self, Port, Record};

/// The module of the steps that take a link of a chain apart, which a
/// chain's proofs import, and its file in the Lake directory.
pub(crate) const MODULE: &str = "Equiv.Chain";
pub(crate) const MODULE_FILE: &str = "Equiv/Chain.lean";

pub(crate) mod held;

use held::Held;

/// How the words of a contract that states a callee's own theorem end.
const STATED: &str = "as its own theorem would state";

/// The names the steps give a link's values: the record's pointer, the
/// inner struct's, the backend's state, the inner Rust struct, the
/// regions the inner call may write, and the handle of an object of the
/// outside world.
const LINK_NAMES: [&str; 6] = ["q", "i", "w", "iv", "rs", "k"];

/// A backend whose own record points to an inner struct of the kind it
/// runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Wrapper {
    /// The stem of its file (`stream_aes_ctr`).
    pub(crate) stem: String,
    /// The port's variant that keeps its state, by its full name
    /// (`rmpv_stream.backend.Priv.AesCtr`), and the Rust field of the host
    /// that holds it (`priv_`).
    pub(crate) ctor: String,
    pub(crate) field: String,
    /// The Rust struct of its state, by its full name.
    pub(crate) payload: String,
    /// The byte of the host's member that points to the record.
    pub(crate) slot: u64,
    /// The member of the record, and the Rust field of the state of the
    /// same name, that hold the inner struct; and the member's byte.
    pub(crate) inner: String,
    pub(crate) byte: u64,
    /// The full names of the record's relation and of its apartness, when
    /// it has one.
    pub(crate) rel: Option<(String, String)>,
}

/// The wrapper the record `own` of a backend's file makes, when its state
/// keeps an inner struct of the kind of `host` (whose Rust struct is
/// `host_ty`): a member that points to one, which the port keeps as an
/// `Option` of the Rust struct in the field of the same name. `rel` is its
/// relation and apartness, by their full names, when it has one.
pub(crate) fn wrapper(
    own: &Record,
    host: &Record,
    host_ty: &str,
    port: &Port<'_>,
    rel: Option<(String, String)>,
) -> Option<Wrapper> {
    let stem = own.owner.clone()?;
    let payload = structs::payload(own)?;
    let (en, var, slot, field) = structs::slot(host, &own.tag, host_ty, &payload, port).ok()?;
    let inner = own
        .members
        .iter()
        .find(|m| m.bits.is_none() && structs::pointee_tag(&m.ty) == Some(host.tag.as_str()))?;
    let want = format!("Option {host_ty}");
    structs::fields(port.text, &payload)?
        .iter()
        .find(|(n, t)| *n == inner.name && *t == want)?;
    Some(Wrapper {
        stem,
        ctor: format!("{}.{en}.{var}", port.root),
        field,
        payload: format!("{}.{payload}", port.root),
        slot,
        inner: inner.name.clone(),
        byte: inner.byte,
        rel,
    })
}

/// A variant of a member whose C function wraps: it calls the dispatcher
/// on its inner struct.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Link {
    /// The variant of the member's enum (`AesCtrGetSize`).
    pub(crate) variant: String,
    /// The instance binder that takes the C function, as the definitions
    /// write it (`Ext.Stream_Stream_aes_ctr_c_get_size`).
    pub(crate) class: String,
    /// The C function and its Rust one, by their full names.
    pub(crate) c: String,
    pub(crate) rust: String,
    /// The Lean type of the C function past the fuel (`Ptr → M I64`), with
    /// `Achates` open, and the number of its arguments.
    pub(crate) ty: String,
    pub(crate) arity: usize,
    pub(crate) wrapper: Wrapper,
}

/// The struct a chain is made of, as its relation names it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Host {
    /// The full names of its relation, apartness and ownership predicates.
    pub(crate) rel: String,
    pub(crate) apart: String,
    pub(crate) own: Option<String>,
    /// The Rust struct's full name.
    pub(crate) rust: String,
    /// The C struct's size in bytes.
    pub(crate) size: u64,
    /// What its steps unfold beside the relation and the apartness, by
    /// full name: its maps of function pointers, and the member
    /// predicates the struct tier opens (`Equiv.RingField`).
    pub(crate) unfold: Vec<String>,
    /// The struct in words (`struct stream`).
    pub(crate) named: String,
}

/// A dispatcher whose member reaches backends that wrap: the cycle of
/// calls the chain closes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Cycle {
    /// The dispatcher's C function, by its full name.
    pub(crate) dispatcher: String,
    /// The dispatcher's theorem: the chain's name.
    pub(crate) theorem: String,
    pub(crate) member: Member,
    pub(crate) host: Host,
    /// The full name of the chain's predicate.
    pub(crate) chain: String,
    pub(crate) links: Vec<Link>,
    /// The variants whose struct holds an object of the outside world.
    pub(crate) held: Vec<Held>,
}

impl Cycle {
    /// The link whose C function is `c`, if one is.
    pub(crate) fn link(&self, c: &str) -> Option<&Link> {
        self.links.iter().find(|l| l.c == c)
    }

    /// The dispatcher's name in C, for the documentation.
    pub(crate) fn c_name(&self) -> &str {
        self.dispatcher
            .rsplit('.')
            .next()
            .unwrap_or(&self.dispatcher)
    }

    /// The world's names, when the chain takes them.
    const fn names(&self) -> &'static str {
        if self.member.names { " names" } else { "" }
    }

    /// The projection of the cycle's closure that gives link `k`'s
    /// function: none for one link, else of the nested pairs.
    fn proj(&self, k: usize) -> String {
        let n = self.links.len();
        if n == 1 {
            String::new()
        } else if k + 1 < n {
            format!("{}.1", ".2".repeat(k))
        } else {
            ".2".repeat(k)
        }
    }

    /// The stem and the variant of each backend that has a constructor of
    /// its own, which the leaf's rules out.
    fn ruled_out(&self) -> impl Iterator<Item = (&str, &str)> {
        let links = self.links.iter().map(|l| (&l.wrapper.stem, &l.variant));
        let held = self.held.iter().map(|h| (&h.holder.stem, &h.variant));
        links.chain(held).map(|(s, v)| (s.as_str(), v.as_str()))
    }

    /// The predicate's text: its constructors, a struct that wraps none,
    /// one for each link, and one for each backend that holds an object of
    /// the outside world.
    pub(crate) fn predicate(&self) -> String {
        let name = self.chain.rsplit('.').next().unwrap_or(&self.chain);
        let (h, f, rt, size) = (
            &self.host,
            &self.member.field,
            &self.host.rust,
            self.host.size,
        );
        let names = self.names();
        let binder = if self.member.names {
            format!("{NAMES_BINDER} ")
        } else {
            String::new()
        };
        let stems: Vec<String> = self
            .links
            .iter()
            .map(|l| format!("`{}.c`'s", l.wrapper.stem))
            .collect();
        let mut s = format!(
            "/-- The {named} at `p` and each {named} it wraps, as `{d}` reaches them through\n\
             the member `{f}`; `rs` lists the bytes of each, which the calls may write. One\n\
             whose `{f}` is {wrapping} keeps the inner one in its own record, apart from\n\
             the outer one and what that points to; one whose `{f}` is no such function\n\
             runs on its own backend, as `{pred}` says.{held} -/\n\
             inductive {name} {binder}(m : Achates.Mem) :\n    \
             Achates.Ptr → {rt} → List (Achates.Ptr × Nat) → Prop\n  \
             | leaf {{p : Achates.Ptr}} {{v : {rt}}} :\n      {pred}{names} m p v →\n",
            named = h.named,
            d = self.c_name(),
            wrapping = stems.join(" or "),
            held = self.held_words(),
            pred = self.member.pred,
        );
        for v in self.ruled_out().map(|(_, v)| v) {
            let _ = writeln!(s, "      (v.{f} = .{v} → False) →");
        }
        let _ = writeln!(s, "      {name}{names} m p v [(p, {size})]");
        for l in &self.links {
            let w = &l.wrapper;
            let _ = writeln!(
                s,
                "  | {} {{p : Achates.Ptr}} {{v : {rt}}} {{q i : Achates.Ptr}} {{w : {}}}\n      \
                 {{iv : {rt}}} {{rs : List (Achates.Ptr × Nat)}} :",
                w.stem, w.payload
            );
            let mut premises = vec![
                format!("v.{f} = .{}", l.variant),
                format!("v.{} = {} w", w.field, w.ctor),
                format!("w.{} = some iv", w.inner),
                format!("Equiv.FieldIs m p {} Achates.Ptr q", w.slot),
            ];
            if let Some((rel, _)) = &w.rel {
                premises.push(format!("{rel} m q w"));
            }
            premises.push(format!("Equiv.FieldIs m q {} Achates.Ptr i", w.byte));
            premises.push(format!("{} m i iv", h.rel));
            if let Some(own) = &h.own {
                premises.push(format!("{own} m i iv"));
            }
            premises.push(format!("{name}{names} m i iv rs"));
            premises.push(format!("(∀ r ∈ rs, {} m p v r.1 r.2)", h.apart));
            if let Some((_, apart)) = &w.rel {
                premises.push(format!("(∀ r ∈ rs, {apart} m q w r.1 r.2)"));
            }
            for p in premises {
                let _ = writeln!(s, "      {p} →");
            }
            let _ = writeln!(s, "      {name}{names} m p v ((p, {size}) :: rs)");
        }
        s.push_str(&self.held_constructors(&format!("{name}{names} m")));
        s
    }
}

/// The top-level groups of a list of binders: `(x : T)`, `[C]`, `{x : T}`.
pub(crate) fn binder_groups(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut cur = String::new();
    for c in s.chars() {
        match c {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth = depth.saturating_sub(1),
            _ => {}
        }
        if depth == 0 && c.is_whitespace() {
            if !cur.trim().is_empty() {
                out.push(cur.trim().to_owned());
            }
            cur.clear();
            continue;
        }
        cur.push(c);
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_owned());
    }
    out
}

/// The name an explicit binder `(x : T)` binds; none for an instance or
/// an implicit binder.
pub(crate) fn bound(group: &str) -> Option<&str> {
    let (name, _) = group.strip_prefix('(')?.split_once(" : ")?;
    (!name.contains(' ')).then_some(name)
}

/// `text` with each identifier `from` (a whole token, dotted names being
/// one token) replaced by `to`.
pub(crate) fn rename(text: &str, from: &str, to: &str) -> String {
    let ident = |c: char| c.is_alphanumeric() || c == '_' || c == '.' || c == '\'';
    let mut out = String::new();
    let mut cur = String::new();
    for c in text.chars() {
        if ident(c) {
            cur.push(c);
            continue;
        }
        out.push_str(if cur == from { to } else { &cur });
        cur.clear();
        out.push(c);
    }
    out.push_str(if cur == from { to } else { &cur });
    out
}

/// A definition's head as a statement applies it (`@f a b ..`): the name
/// and each argument, split at the spaces outside brackets.
fn head_args(head: &str) -> Option<(String, Vec<String>)> {
    let rest = head.strip_prefix('@')?;
    let mut groups = binder_groups(rest).into_iter();
    let name = groups.next()?;
    Some((name, groups.collect()))
}

/// The head `head` of a definition whose instance binders are `classes`,
/// with each class of the cycle (`links`) given `⟨(<cyc> fuel)<proj>⟩`,
/// `cyc` the closure's name.
pub(crate) fn closed_head(
    head: &str,
    classes: &[String],
    cycle: &Cycle,
    cyc: &str,
) -> Option<String> {
    let (name, mut args) = head_args(head)?;
    if args.len() != classes.len() {
        return None;
    }
    for (k, l) in cycle.links.iter().enumerate() {
        let i = classes.iter().position(|c| *c == l.class)?;
        let slot = args.get_mut(i)?;
        *slot = format!("⟨({cyc} fuel){}⟩", cycle.proj(k));
    }
    Some(format!("@{name} {}", args.join(" ")))
}

/// What a theorem's statement says, in the parts a chain's steps take.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Parts {
    /// The binders before the memory, the world's state left out.
    pub(crate) pre: Vec<String>,
    /// The hypotheses on the memory alone, before the struct.
    pub(crate) mem: Vec<String>,
    /// The world's state, when the port takes it: `(h : H)`.
    pub(crate) state: Option<String>,
    /// The struct's C parameter.
    pub(crate) arg: String,
    /// The post: `R` of `Equiv.Equal R ..`, with `RS` for the regions the
    /// call may write.
    pub(crate) post: String,
    /// The Rust side, applied to `v_<arg>`.
    pub(crate) rust: String,
}

/// The parts of the statement `text` (a dispatcher's, with the binders of
/// its contracts not yet added) of one struct argument, whose relation is
/// `rel` and size `size`; none for another shape.
pub(crate) fn parts(text: &str, rel: &str, size: u64) -> Option<Parts> {
    let after = text.split_once("\ntheorem ")?.1;
    let (head, claim) = after.split_once(" :\n    Equiv.Equal ")?;
    let (_, binders) = head.split_once(' ')?;
    let groups = binder_groups(binders);
    let m = groups.iter().position(|g| g == "(m : Achates.Mem)")?;
    let arg_at = groups
        .iter()
        .position(|g| g.ends_with(" : Achates.Ptr)") && bound(g).is_some())?;
    let arg = bound(groups.get(arg_at)?)?.to_owned();
    // The struct's own binders, and nothing else after it.
    let own = [
        format!("(v_{arg} : "),
        format!("(h_{arg} : {rel} m {arg} v_{arg})"),
        format!("(h_{arg}_backend"),
        format!("(h_{arg}_own : "),
    ];
    if !groups
        .get(arg_at + 1..)?
        .iter()
        .all(|g| own.iter().any(|o| g.starts_with(o.as_str())))
    {
        return None;
    }
    let state = groups
        .get(..m)?
        .iter()
        .find(|g| g.ends_with(" : H)"))
        .cloned();
    let pre = groups
        .get(..m)?
        .iter()
        .filter(|g| Some(*g) != state.as_ref())
        .cloned()
        .collect();
    let mem = groups.get(m + 1..arg_at)?.to_vec();
    let mut lines = claim.lines();
    let post = lines.next()?.trim();
    let regions = format!("Equiv.UnchangedIn m m' [({arg}, {size})]");
    if !post.contains(&regions) {
        return None;
    }
    let post = post.replacen(&regions, "Equiv.UnchangedIn m m' RS", 1);
    let _c = lines.next()?;
    let rust = lines.next()?.trim().strip_suffix(" := by")?;
    let rust = rust
        .strip_prefix('(')
        .and_then(|r| r.strip_suffix(')'))
        .unwrap_or(rust)
        .to_owned();
    Some(Parts {
        pre,
        mem,
        state,
        arg,
        post,
        rust,
    })
}

/// Everything a chain's steps say, for the files of the dispatcher and of
/// each wrapping backend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Chain {
    pub(crate) cycle: Cycle,
    pub(crate) parts: Parts,
    /// The binders of the contracts, the cycle's left out.
    pub(crate) world: Vec<String>,
    /// The dispatcher's head with `CYC` for the closure's name, and each
    /// link's, in the order of the links.
    pub(crate) head: String,
    pub(crate) heads: Vec<String>,
    /// The script of the step at a struct that wraps none: the
    /// dispatcher's own proof, as its theorem was proved.
    pub(crate) leaf: String,
    /// The port's recursive definitions the dispatcher unfolds once.
    pub(crate) once: Vec<String>,
    /// The modules the dispatcher's proof imports, and the digest of what
    /// it reaches: a wrapping backend's proof restates its steps.
    pub(crate) imports: Vec<String>,
    pub(crate) sources: String,
}

/// What the theorem of a function of a cycle is made of: its statement's
/// linked values, with the cycle's binders closed.
impl Chain {
    /// The chain of `cycle` from the dispatcher's statement `text` (before
    /// its contracts' binders), its values `linked`, the classes of its
    /// instance binders `classes`, each link's head and classes (`links`,
    /// by the link's C function), its proof's script `leaf` and the
    /// definitions it unfolds once `once`; none for a shape the steps do
    /// not take.
    pub(crate) fn new(
        cycle: &Cycle,
        text: &str,
        linked: &Linked,
        classes: &[String],
        links: &BTreeMap<String, (String, Vec<String>)>,
        leaf: String,
        once: Vec<String>,
    ) -> Option<Self> {
        let parts = parts(text, &cycle.host.rel, cycle.host.size)?;
        let names: Vec<&str> = parts
            .pre
            .iter()
            .chain(&parts.mem)
            .filter_map(|g| bound(g))
            .chain([parts.arg.as_str(), "m", "fuel"])
            .collect();
        if LINK_NAMES.iter().any(|n| names.contains(n)) {
            return None;
        }
        let head = closed_head(&linked.head, classes, cycle, "CYC")?;
        let mut heads = Vec::new();
        for l in &cycle.links {
            let (h, cs) = links.get(&l.c)?;
            heads.push(closed_head(h, cs, cycle, "CYC")?);
        }
        let world = open_binders(linked, cycle);
        Some(Self {
            cycle: cycle.clone(),
            parts,
            world,
            head,
            heads,
            leaf,
            once,
            imports: Vec::new(),
            sources: String::new(),
        })
    }

    /// The statement `text` binds every name the steps take their world
    /// by: a wrapping backend's theorem can give them to `chain`.
    pub(crate) fn takes(&self, text: &str) -> bool {
        let head = text
            .split_once("\ntheorem ")
            .and_then(|(_, t)| t.split_once(" :\n    Equiv.Equal "))
            .map_or("", |(h, _)| h);
        let groups = binder_groups(head);
        let names: Vec<&str> = groups.iter().filter_map(|g| bound(g)).collect();
        let args = seen::resolve(&self.args(), false);
        args.split_whitespace().all(|a| names.contains(&a))
    }

    /// The names the steps take their world by, in order: the binders
    /// before the memory, the memory and its hypotheses, the contracts.
    fn args(&self) -> String {
        let p = &self.parts;
        let mut out: Vec<&str> = p.pre.iter().filter_map(|g| bound(g)).collect();
        out.push(if p.state.is_some() {
            "⟪sees ⟫m"
        } else {
            "m"
        });
        out.extend(p.mem.iter().filter_map(|g| bound(g)));
        out.extend(self.world.iter().filter_map(|g| bound(g)));
        out.join(" ")
    }

    /// The binders the steps start with.
    fn binders(&self) -> String {
        let p = &self.parts;
        let mut out: Vec<&str> = p.pre.iter().map(String::as_str).collect();
        if p.state.is_some() {
            out.push("⟪(sees : Nat → H → Prop) ⟫(m : Achates.Mem)");
        } else {
            out.push("(m : Achates.Mem)");
        }
        out.extend(p.mem.iter().map(String::as_str));
        out.extend(self.world.iter().map(String::as_str));
        out.join(" ")
    }

    /// The world's state as the steps bind it, its name, and the
    /// quantifier over it. What only the steps in a world that goes on take
    /// is marked ([`seen`](super::seen)).
    fn state(&self) -> (String, String, String) {
        self.parts.state.as_deref().and_then(bound).map_or_else(
            || (String::new(), String::new(), String::new()),
            |h| {
                (
                    format!(" ({h} : H)⟪ (h_sees : sees m.world {h})⟫"),
                    format!(" {h}⟪ h_sees⟫"),
                    format!("∀ {h} : H, ⟪sees m.world {h} → ⟫"),
                )
            },
        )
    }

    /// The post for the regions `rs` and the struct at `p`.
    fn post(&self, rs: &str, p: &str) -> String {
        rename(&self.parts.post.replacen("RS", rs, 1), &self.parts.arg, p)
    }

    /// The dispatcher on the struct at `p` at fuel `fuel`, in the file of
    /// `prefix`.
    fn disp(&self, prefix: &str, fuel: &str, p: &str) -> String {
        let head = rename(
            &self.head.replace("CYC", &format!("{prefix}.cyc")),
            "fuel",
            fuel,
        );
        format!("{head} {fuel} {p}")
    }

    /// The Rust side on the struct `v`.
    fn rust_on(&self, v: &str) -> String {
        rename(&self.parts.rust, &format!("v_{}", self.parts.arg), v)
    }

    /// The declarations the proof of a theorem of the cycle, `prefix`,
    /// starts with, each step under `budget` (a line that sets one).
    pub(crate) fn aux(&self, prefix: &str, budget: &str) -> String {
        let mut s = closure(&self.cycle, &self.world, &self.heads, prefix);
        s.push('\n');
        s.push_str(&self.leaf_step(prefix, budget));
        for (l, head) in self.cycle.links.iter().zip(&self.heads) {
            s.push('\n');
            s.push_str(&self.link_step(prefix, budget, l, head));
        }
        for h in &self.cycle.held {
            s.push('\n');
            s.push_str(&self.held_step(prefix, budget, h));
        }
        s.push('\n');
        s.push_str(budget);
        s.push_str(&self.induction(prefix));
        s
    }

    /// The step at a struct that wraps none.
    fn leaf_step(&self, prefix: &str, budget: &str) -> String {
        let (a, c) = (&self.parts.arg, &self.cycle);
        let (state, _, _) = self.state();
        let names = c.names();
        let mut hyps = format!(
            "({a} : Achates.Ptr) (v_{a} : {rt}) (h_{a} : {rel} m {a} v_{a}) \
             (h_{a}_backends_{f} : {pred}{names} m {a} v_{a})",
            rt = c.host.rust,
            rel = c.host.rel,
            f = c.member.field,
            pred = c.member.pred,
        );
        for (stem, variant) in c.ruled_out() {
            let f = &c.member.field;
            let _ = write!(hyps, " (h_{a}_not_{stem} : v_{a}.{f} = .{variant} → False)");
        }
        if let Some(own) = &c.host.own {
            let _ = write!(hyps, " (h_{a}_own : {own} m {a} v_{a})");
        }
        let script = self.leaf.replace('\n', "\n  ");
        format!(
            "{budget}/-- The step of `{prefix}.chain` at a {named} that wraps none: as `{d}`'s own\n\
             theorem was proved, with the wrapping backends ruled out. -/\n\
             theorem {prefix}.chain_leaf {} {hyps} (fuel : Nat){state} :\n    \
             Equiv.Equal {}\n      (fun _ => {}) m\n      ({}) := by\n  {script}\n",
            self.binders(),
            self.post(&format!("[({a}, {})]", c.host.size), a),
            self.disp(prefix, "fuel", a),
            self.rust_on(&format!("v_{a}")),
            named = c.host.named,
            d = c.c_name(),
        )
    }

    /// The step at a struct that wraps another through the link `l`, whose
    /// C function's head is `head`.
    fn link_step(&self, prefix: &str, budget: &str, l: &Link, head: &str) -> String {
        let (a, c, w) = (&self.parts.arg, &self.cycle, &l.wrapper);
        let (state, _, forall) = self.state();
        let rt = &c.host.rust;
        let mut hyps = format!(
            "({a} : Achates.Ptr) (v_{a} : {rt}) (q i : Achates.Ptr) (w : {}) (iv : {rt}) \
             (rs : List (Achates.Ptr × Nat)) (hg : v_{a}.{} = .{}) (hpriv : v_{a}.{} = {} w) \
             (hinner : w.{} = some iv) (hq : Equiv.FieldIs m {a} {} Achates.Ptr q)",
            w.payload, c.member.field, l.variant, w.field, w.ctor, w.inner, w.slot
        );
        if let Some((rel, _)) = &w.rel {
            let _ = write!(hyps, " (hw : {rel} m q w)");
        }
        let _ = write!(
            hyps,
            " (hi : Equiv.FieldIs m q {} Achates.Ptr i) (h_i : {} m i iv)",
            w.byte, c.host.rel
        );
        if let Some(own) = &c.host.own {
            let _ = write!(hyps, " (h_i_own : {own} m i iv)");
        }
        let _ = write!(
            hyps,
            " (ha : ∀ r ∈ rs, {} m {a} v_{a} r.1 r.2)",
            c.host.apart
        );
        if let Some((_, apart)) = &w.rel {
            let _ = write!(hyps, " (hb : ∀ r ∈ rs, {apart} m q w r.1 r.2)");
        }
        let _ = write!(hyps, " (h_{a} : {} m {a} v_{a})", c.host.rel);
        if let Some(own) = &c.host.own {
            let _ = write!(hyps, " (h_{a}_own : {own} m {a} v_{a})");
        }
        let mut unfold = vec![c.host.rel.clone(), c.host.apart.clone()];
        if let Some((rel, apart)) = &w.rel {
            unfold.extend([rel.clone(), apart.clone()]);
        }
        unfold.extend(c.host.unfold.iter().cloned());
        let fn_name = head_args(head).map(|(n, _)| n).unwrap_or_default();
        let script = format!(
            "keep_rels\n  keep_apart{}\n  equiv_struct [{prefix}.cyc, {fn_name}, {}]",
            self.opened(&l.rust),
            unfold.join(", ")
        );
        format!(
            "{budget}/-- The step of `{prefix}.chain` at a {named} whose `{f}` is `{stem}.c`'s, which\n\
             wraps the {named} at `i`: `{d}` on it at one call lower is `h_inner`. -/\n\
             theorem {prefix}.chain_{stem} {} {hyps} (fuel : Nat){state}\n    \
             (h_inner : {forall}Equiv.Equal {}\n      (fun _ => {}) m\n      ({})) :\n    \
             Equiv.Equal {}\n      (fun _ => {}) m\n      ({}) := by\n  {script}\n",
            self.binders(),
            self.post("rs", "i"),
            self.disp(prefix, "fuel", "i"),
            self.rust_on("iv"),
            self.post(&format!("(({a}, {}) :: rs)", c.host.size), a),
            self.disp(prefix, "(fuel + 1)", a),
            self.rust_on(&format!("v_{a}")),
            named = c.host.named,
            f = c.member.field,
            stem = w.stem,
            d = c.c_name(),
        )
    }

    /// The lines of a script that open the dispatcher on both sides, down
    /// to the Rust function `rust` of the struct's backend.
    fn opened(&self, rust: &str) -> String {
        let mut s = String::new();
        for d in self.once.iter().map(String::as_str).chain([rust]) {
            let _ = write!(s, "\n  try unfold {d}");
        }
        let d_name = head_args(&self.head).map(|(n, _)| n).unwrap_or_default();
        let _ = write!(s, "\n  unfold {d_name}\n  repeat proj_mk");
        s
    }

    /// The struct's ownership hypothesis as an argument, when it has one.
    fn own_arg(&self) -> String {
        self.cycle
            .host
            .own
            .as_ref()
            .map_or_else(String::new, |_| format!(" h_{}_own", self.parts.arg))
    }

    /// The hypotheses a link's constructor takes, as a pattern names
    /// them.
    fn link_pattern(&self, w: &Wrapper) -> String {
        let mut s = String::from("hg hpriv hinner hq");
        if w.rel.is_some() {
            s.push_str(" hw");
        }
        s.push_str(" hi h_i");
        if self.cycle.host.own.is_some() {
            s.push_str(" h_i_own");
        }
        s.push_str(" hc ha");
        if w.rel.is_some() {
            s.push_str(" hb");
        }
        s
    }

    /// The induction over the chain.
    fn induction(&self, prefix: &str) -> String {
        let (a, cy) = (&self.parts.arg, &self.cycle);
        let (_, h, forall) = self.state();
        let own = cy.host.own.as_ref();
        let own_hyp = own.map_or_else(String::new, |o| format!("{o} m {a} v_{a} → "));
        let own_arg = self.own_arg();
        let i_own = if own.is_some() { " h_i_own" } else { "" };
        let args = self.args();
        let nots: Vec<String> = (0..cy.ruled_out().count())
            .map(|k| format!("hn{k}"))
            .collect();
        let mut out = format!(
            "/-- `{d}` on the {named} at `{a}` and each one it wraps, at any fuel no\n\
             less than their number: by induction over the chain. -/\n\
             theorem {prefix}.chain {} ({a} : Achates.Ptr) (v_{a} : {rt})\n    \
             (rs : List (Achates.Ptr × Nat)) (h_{a}_chain : {chain}{names} m {a} v_{a} rs) :\n    \
             {rel} m {a} v_{a} → {own_hyp}∀ fuel, rs.length ≤ fuel → {forall}\n    \
             Equiv.Equal {}\n      (fun _ => {}) m\n      ({}) := by\n  \
             induction h_{a}_chain with\n  \
             | leaf hb {nots} =>\n    \
             intro h_{a}{own_arg} fuel hf{h}\n    \
             exact {prefix}.chain_leaf {args} _ _ h_{a} hb {nots}{own_arg} fuel{h}\n",
            self.binders(),
            self.post("rs", a),
            self.disp(prefix, "fuel", a),
            self.rust_on(&format!("v_{a}")),
            d = cy.c_name(),
            named = cy.host.named,
            rt = cy.host.rust,
            chain = cy.chain,
            names = cy.names(),
            rel = cy.host.rel,
            nots = nots.join(" "),
        );
        for l in &cy.links {
            let pat = self.link_pattern(&l.wrapper);
            let used = pat.replace(" hc", "");
            let _ = write!(
                out,
                "  | {stem} {pat} ih =>\n    \
                 intro h_{a}{own_arg} fuel hf{h}\n    \
                 simp only [List.length_cons] at hf\n    \
                 obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩\n    \
                 exact {prefix}.chain_{stem} {args} _ _ _ _ _ _ _ {used} h_{a}{own_arg} fuel{h}\n      \
                 (ih h_i{i_own} fuel (by omega))\n",
                stem = l.wrapper.stem,
            );
        }
        out.push_str(&self.held_cases(prefix));
        out
    }

    /// The dispatcher's script: its chain at fuel no less than the chain's
    /// length.
    pub(crate) fn dispatcher_script(&self, prefix: &str) -> String {
        let a = &self.parts.arg;
        let (_, h, _) = self.state();
        let own = self.own_arg();
        format!(
            "exact ⟨rs.length, fun fuel hf => Equiv.agree_of_equal_const\n  \
             ({prefix}.chain {} {a} v_{a} rs h_{a}_chain h_{a}{own} fuel hf{h})⟩",
            self.args()
        )
    }

    /// The script of the theorem of the link `l`'s C function: the chain
    /// at the struct is that link's, whose inner chain gives the call.
    pub(crate) fn link_script(&self, prefix: &str, l: &Link) -> Option<String> {
        let (a, cy) = (&self.parts.arg, &self.cycle);
        let at = cy.links.iter().position(|x| x == l)?;
        let (_, h, _) = self.state();
        let field = &cy.member.field;
        let nots: Vec<String> = (0..cy.ruled_out().count())
            .map(|j| {
                if j == at {
                    format!("hn{j}")
                } else {
                    "_".to_owned()
                }
            })
            .collect();
        let mut out = format!(
            "cases h_{a}_chain with\n| leaf _ {} => exact (hn{at} h_{a}_{field}).elim\n",
            nots.join(" ")
        );
        for (stem, _) in cy.ruled_out().filter(|(_, v)| *v != l.variant) {
            let _ = writeln!(
                out,
                "| {stem} hg => exact nomatch h_{a}_{field}.symm.trans hg"
            );
        }
        let wr = &l.wrapper;
        let i_own = if cy.host.own.is_some() {
            " h_i_own"
        } else {
            ""
        };
        let lam = if h.is_empty() {
            String::new()
        } else {
            format!("fun{h} => ")
        };
        let mut unfold = vec![cy.host.rel.clone(), cy.host.apart.clone()];
        if let Some((rel, apart)) = &wr.rel {
            unfold.extend([rel.clone(), apart.clone()]);
        }
        unfold.extend(cy.host.unfold.iter().cloned());
        let _ = write!(
            out,
            "| @{stem} _ _ q i w iv rs {pat} =>\n  \
             refine ⟨rs.length, fun fuel hf => Equiv.agree_of_equal_const ?_⟩\n  \
             have h_inner := {lam}{prefix}.chain {args} i iv rs hc h_i{i_own} fuel hf{h}\n  \
             clear hc\n  keep_rels\n  keep_apart\n  try unfold {rust}\n  repeat proj_mk\n  \
             equiv_struct [{c_fn}, {}]",
            unfold.join(", "),
            stem = wr.stem,
            pat = self.link_pattern(wr),
            args = self.args(),
            rust = l.rust,
            c_fn = l.c,
        );
        Some(out)
    }
}

/// The closure of `cycle` at fuel `n`, as `<prefix>.cyc`: `world` holds the
/// binders of the contracts, whose classes it takes, and `heads` the head of
/// each link's C function, with `CYC` for the closure's name.
pub(crate) fn closure(cycle: &Cycle, world: &[String], heads: &[String], prefix: &str) -> String {
    let links = &cycle.links;
    let tys: Vec<String> = links.iter().map(|l| format!("({})", l.ty)).collect();
    let stop: Vec<String> = links
        .iter()
        .map(|l| format!("fun{} => throw .outOfFuel", " _".repeat(l.arity)))
        .collect();
    let deeper: Vec<String> = links
        .iter()
        .zip(heads)
        .map(|(l, h)| {
            let xs: Vec<String> = (1..=l.arity).map(|k| format!("a{k}")).collect();
            let head = rename(&h.replace("CYC", &format!("{prefix}.cyc")), "fuel", "n");
            format!("fun {} => {head} n {}", xs.join(" "), xs.join(" "))
        })
        .collect();
    let tuple = |xs: &[String], sep: &str| {
        if xs.len() == 1 {
            xs.concat()
        } else {
            format!("({})", xs.join(sep))
        }
    };
    format!(
        "open Achates in\n\
         /-- The C functions of `{d}`'s cycle, each with its own parameters of the\n\
         cycle given by this closure one call lower: the C program's recursion, `n`\n\
         calls deep. -/\n\
         def {prefix}.cyc {} : Nat → {}\n  | 0 => {}\n  | n + 1 =>\n    {}\n",
        classes(world),
        tys.join(" × "),
        tuple(&stop, ", "),
        tuple(&deeper, ",\n     "),
        d = cycle.c_name(),
    )
}

/// The instance binders among the binder groups `world`.
pub(crate) fn classes(world: &[String]) -> String {
    let own: Vec<&str> = world
        .iter()
        .filter(|g| g.starts_with('['))
        .map(String::as_str)
        .collect();
    own.join(" ")
}

/// The binders of the contracts in `linked`, the cycle's left out.
pub(crate) fn open_binders(linked: &Linked, cycle: &Cycle) -> Vec<String> {
    linked
        .binders
        .iter()
        .filter(|b| *b != NAMES_BINDER)
        .flat_map(|b| binder_groups(b))
        .filter(|g| !cycle.links.iter().any(|l| closes(g, l)))
        .collect()
}

/// The binder group `g` is the cycle's link `l`'s: its instance binder or
/// its contract.
fn closes(g: &str, l: &Link) -> bool {
    let class = l.class.strip_prefix("Ext.").unwrap_or(&l.class);
    g.ends_with(&format!(".Ext.{class}]")) || g.starts_with(&format!("(contract_{class} : "))
}

/// `linked` with the cycle's binders closed: no contract for them, the
/// head gives each `⟨(<prefix>.cyc fuel)<proj>⟩`, and their C functions are
/// among the callees given their emitted definitions; the classes of the
/// definition's instance binders are `classes`.
pub(crate) fn close(
    linked: &Linked,
    classes: &[String],
    cycle: &Cycle,
    prefix: &str,
) -> Option<Linked> {
    let mut out = linked.clone();
    out.head = closed_head(&linked.head, classes, cycle, &format!("{prefix}.cyc"))?;
    out.binders = linked
        .binders
        .iter()
        .filter(|b| {
            !binder_groups(b)
                .iter()
                .any(|g| cycle.links.iter().any(|l| closes(g, l)))
        })
        .cloned()
        .collect();
    let hyps: Vec<String> = cycle
        .links
        .iter()
        .map(|l| {
            format!(
                "contract_{}",
                l.class.strip_prefix("Ext.").unwrap_or(&l.class)
            )
        })
        .collect();
    out.contracts
        .retain(|c| !hyps.iter().any(|h| c.contains(&format!("(`{h}`)"))));
    out.rust.retain(|(h, _)| !hyps.contains(h));
    out.stated = out.contracts.iter().any(|c| c.contains(STATED));
    for l in &cycle.links {
        if !out.emitted.contains(&l.c) {
            out.emitted.push(l.c.clone());
        }
    }
    Some(out)
}

/// The dispatcher's statement `text` (before its contracts' binders),
/// about the chain at its struct argument `arg` instead of the backends of
/// its member: the regions the call may write are the chain's.
pub(crate) fn dispatcher_text(text: &str, cycle: &Cycle, arg: &str) -> Option<String> {
    let f = &cycle.member.field;
    let names = cycle.names();
    let old = format!(
        " (h_{arg}_backends_{f} : {}{names} m {arg} v_{arg})",
        cycle.member.pred
    );
    if !text.contains(&old) {
        return None;
    }
    let new = format!(
        " (rs : List (Achates.Ptr × Nat)) (h_{arg}_chain : {}{names} m {arg} v_{arg} rs)",
        cycle.chain
    );
    regions(&text.replacen(&old, &new, 1), cycle, arg)
}

/// A link's statement `text` (before its contracts' binders), about the
/// chain at its struct argument `arg`, whose member holds the link's C
/// function: the backend's own hypothesis gives way to the chain's, which
/// says more.
pub(crate) fn link_text(text: &str, cycle: &Cycle, l: &Link, arg: &str) -> Option<String> {
    let f = &cycle.member.field;
    let names = cycle.names();
    let rel = format!("(h_{arg} : {} m {arg} v_{arg})", cycle.host.rel);
    let mut text = text.to_owned();
    if let Some(at) = text.find(&format!(" (h_{arg}_backend : ")) {
        let end = group_end(&text, at + 1)?;
        text.replace_range(at..end, "");
    }
    if !text.contains(&rel) {
        return None;
    }
    let new = format!(
        "{rel} (rs : List (Achates.Ptr × Nat)) (h_{arg}_chain : {}{names} m {arg} v_{arg} rs) \
         (h_{arg}_{f} : v_{arg}.{f} = .{})",
        cycle.chain, l.variant
    );
    text = text.replacen(&rel, &new, 1);
    if cycle.member.names && !text.contains(NAMES_BINDER) {
        text = text.replacen(
            "(m : Achates.Mem)",
            &format!("{NAMES_BINDER} (m : Achates.Mem)"),
            1,
        );
    }
    regions(&text, cycle, arg)
}

/// The end of the bracketed group that opens at the byte `start` of
/// `text`: the byte after the bracket that closes it.
fn group_end(text: &str, start: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (i, c) in text.get(start..)?.char_indices() {
        match c {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(start + i + c.len_utf8());
                }
            }
            _ => {}
        }
    }
    None
}

/// `text` with the regions its call may write the chain's (`rs`).
fn regions(text: &str, cycle: &Cycle, arg: &str) -> Option<String> {
    let old = format!("Equiv.UnchangedIn m m' [({arg}, {})]", cycle.host.size);
    text.contains(&old)
        .then(|| text.replacen(&old, "Equiv.UnchangedIn m m' rs", 1))
}

/// The hypotheses of a statement about a chain, in words.
pub(crate) fn preconditions(cycle: &Cycle, arg: &str, link: Option<&Link>) -> Vec<String> {
    let stems: Vec<String> = cycle
        .links
        .iter()
        .map(|l| format!("`{}.c`", l.wrapper.stem))
        .collect();
    let mut out = vec![format!(
        "`{arg}` and each {named} it wraps (the inner one of a backend of {}) are as `{}` \
         says: one that wraps none runs on its own backend, and each inner one, its struct \
         and what its members point to share no byte with the outer one, what that one's \
         members point to, or the backend's own record; the call may write the bytes of \
         each of them (`rs`){}",
        stems.join(" or "),
        cycle.chain,
        held::words(cycle),
        named = cycle.host.named,
    )];
    if let Some(l) = link {
        out.push(format!(
            "the function `{}` of `{arg}` is `{}.c`'s",
            cycle.member.field, l.wrapper.stem
        ));
    }
    out
}

/// A definition's linked values, and the classes of its instance binders.
pub(crate) type LinkedOf = (Linked, Vec<String>);

/// The heads and classes of each link's C function as its own statement
/// applies it, by the link's C function: `link` gives a definition's
/// linked values.
pub(crate) fn link_heads(
    cycle: &Cycle,
    link: &dyn Fn(&str) -> Option<LinkedOf>,
) -> Option<BTreeMap<String, (String, Vec<String>)>> {
    let mut out = BTreeMap::new();
    for l in &cycle.links {
        let (linked, classes) = link(&l.c)?;
        out.insert(l.c.clone(), (linked.head, classes));
    }
    Some(out)
}

#[cfg(test)]
#[path = "chain_tests.rs"]
mod tests;
