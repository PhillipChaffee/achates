//! Freeing a struct and each struct its backend keeps.
//!
//! `stream.c`'s `free_stream` calls the function its stream's `close` member
//! holds and frees the stream with `talloc_free`. Three backends keep other
//! streams in their own record (`stream_aes_ctr.c`, `stream_slice.c` and
//! `stream_concat.c`), and their `s_close` calls `free_stream` on each. So
//! one call can free a tree of streams, each the root of a talloc tree of
//! its own. A frame that says that a call keeps every block of the memory
//! before it (`Equiv.UnchangedIn`) is false of `free_stream` and of those
//! three closing functions; theirs is `Equiv.Freed` (`Equiv/Freed.lean`): the
//! blocks of the trees freed are gone, and every other block is as it was.
//!
//! Three definitions, in a module of their own ([`module`]), say what the
//! theorems take:
//!
//! * `Closes_<tag>`: what the call takes of one struct;
//! * `Kept_<tag>`: the structs that struct's backend keeps;
//! * `Chain_<theorem>`: the struct, or NULL for none, and each struct it
//!   keeps, and those they keep (`Equiv.Wraps`), with the list of their
//!   first blocks, which are the trees the call frees.
//!
//! The theorem of the freeing function and of each closing function that
//! calls it back close the cycle of calls they make, as [`super::chain`]
//! does: `<theorem>.cyc n` is the C program's recursion, `n` calls deep. The
//! proof ([`proof`]) is one step for each function the member may hold, and
//! the induction over `Equiv.Wraps` (`Equiv/Closing.lean`).

use std::fmt::Write as _;

use super::chain::{Cycle, Link, Wrapper};
use super::lean::{self, Def};
use super::shape::BackendArg;
use super::structs::{self, Port, Record};
use super::world::{self, Takes};

#[path = "closing_proof.rs"]
pub(crate) mod proof;

/// The module of the proofs' steps.
pub(crate) const MODULE: &str = "Equiv.Closing";

/// The module of the predicates the definitions name (`Equiv.Wraps`).
pub(crate) const WRAPS: &str = "Equiv.Wraps";

/// The module of the world whose freeing method returns (`Equiv.frees`),
/// which the statements name.
pub(crate) const FREES_WORLD: &str = "Equiv.Frees";

/// The module of an open context and of the call that frees it.
pub(crate) const CONTEXT: (&str, &str) = ("Equiv.AvioClose", "Equiv/AvioClose.lean");

/// The files of [`MODULE`], [`WRAPS`] and the modules they alone import:
/// their text is in the key of each theorem of this kind.
pub(crate) const FILES: [&str; 7] = [
    "Equiv/Dtor.lean",
    "Equiv/Freed.lean",
    "Equiv/Frees.lean",
    "Equiv/AvioClose.lean",
    "Equiv/Wraps.lean",
    "Equiv/Keeps.lean",
    "Equiv/Closing.lean",
];

/// The call that ends an object of the world whose block the model's memory
/// has (`Equiv.Host.avioClose`): a closing function that makes it frees that
/// block with the struct's tree.
pub(crate) const ENDS: &str = "Ext.avio_close.call ";

/// The run of a freed tree's destructor in the emitted C, which the freeing
/// function ends with.
const FREES: &str = "Talloc.ta_free_run ";

/// The one destructor such a run may find (`Equiv.aesPrivDtor`), as
/// `Ptr.fn` names it.
pub(crate) const DTOR: &str = "Stream.Stream_aes_ctr_c.priv_destructor";

/// The C function whose body is `body` frees a talloc tree that may hold a
/// destructor, and [`DTOR`] is the one it may run.
pub(crate) fn frees(body: &str) -> bool {
    let ours = format!("{DTOR}\"");
    let mut runs = body.split(FREES).skip(1).peekable();
    runs.peek().is_some()
        && runs.all(|run| {
            let arms = run.split_once("| _ =>").map_or(run, |(arms, _)| arms);
            arms.split("| Ptr.fn \"")
                .skip(1)
                .all(|arm| arm.starts_with(&ours))
        })
}

/// How the record of a backend keeps structs of the kind it runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Keeps {
    /// In one pointer member, NULL where the port keeps none.
    One,
    /// In an array whose pointer is the record's first member and whose
    /// length is its `int` member at the byte `count`; the port's function
    /// has a loop over the vector it takes from its state.
    Each { count: u64 },
}

/// A function that closes a struct on a backend that keeps no other.
#[derive(Debug, Clone)]
pub(crate) struct Leaf {
    /// The variant of the member's enum.
    pub(crate) variant: String,
    /// The C function and its Rust one, by their full names.
    pub(crate) c: String,
    pub(crate) rust: String,
    /// The backend its struct runs on.
    pub(crate) backend: BackendArg,
    /// It frees the block the struct's pointer to its backend's record
    /// points to ([`ENDS`]).
    pub(crate) ends: bool,
}

/// A function the closing member may hold.
#[derive(Debug, Clone)]
pub(crate) enum Arm {
    /// It frees each struct its backend's record keeps, by calling the
    /// freeing function back.
    Keeper(Box<Link>, Keeps),
    /// It frees none, and has a theorem of its own.
    Leaf(Leaf),
}

/// The port's functions the proof takes apart.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PortSide {
    /// The class of the outside world (`rmpv_stream.host.Host`).
    pub(crate) host: String,
    /// The function that closes a struct: it calls the member's function,
    /// where the member holds one (`stream.stream_close`).
    pub(crate) close: String,
    /// The one that calls the function each variant stands for
    /// (`backend.call_close`).
    pub(crate) call: String,
    /// The world's method that frees a closed struct (`talloc_free`).
    pub(crate) free: String,
}

/// A function that frees a struct and each struct its backend keeps.
#[derive(Debug, Clone)]
pub(crate) struct Closing {
    /// The cycle of calls it makes with the closing functions that call it
    /// back, which are the cycle's links.
    pub(crate) cycle: Cycle,
    /// Its Rust counterpart, by its full name.
    pub(crate) rust: String,
    /// What the function each variant stands for does, in the order of the
    /// variants; `Null` is not among them.
    pub(crate) arms: Vec<Arm>,
    /// The map from the variants to the C functions, by its full name, and
    /// the byte of the member that holds one.
    pub(crate) map: String,
    pub(crate) byte: u64,
    /// The byte of the struct's pointer to its backend's record.
    pub(crate) slot: u64,
    pub(crate) port: PortSide,
}

/// The wrapper the record `own` of a backend's file makes when its first
/// member is an array of pointers to structs of the kind of `host` (whose
/// Rust struct is `host_ty`), which the port keeps as a `Vec` in the field of
/// the same name, and an `int` member holds how many they are (`num_<name>`),
/// which the port does not keep. `loop_of` is the port's loop over the
/// vector, by the Rust module of the file.
pub(crate) fn array(
    own: &Record,
    host: &Record,
    host_ty: &str,
    port: &Port<'_>,
    rust: &str,
) -> Option<(Wrapper, Keeps)> {
    let stem = own.owner.clone()?;
    let payload = structs::payload(own)?;
    let (en, var, slot, field) = structs::slot(host, &own.tag, host_ty, &payload, port).ok()?;
    let ty = format!("ptr<ptr<struct {}>>", host.tag);
    let inner = own
        .members
        .iter()
        .find(|m| m.bits.is_none() && m.ty == ty && m.byte == 0)?;
    let count = own.members.iter().find(|m| {
        m.bits.is_none() && m.ty == "int:i32" && m.name == format!("num_{}", inner.name)
    })?;
    let fields = structs::fields(port.text, &payload)?;
    let want = format!("alloc.vec.Vec {host_ty}");
    fields
        .iter()
        .find(|(n, t)| *n == inner.name && *t == want)?;
    let payload = format!("{}.{payload}", port.root);
    takes_each(port, &format!("{rust}_loop"), host_ty)?;
    let keeps = Keeps::Each { count: count.byte };
    let wrapper = Wrapper {
        stem,
        ctor: format!("{}.{en}.{var}", port.root),
        field,
        payload,
        slot,
        inner: inner.name.clone(),
        byte: inner.byte,
        rel: None,
    };
    Some((wrapper, keeps))
}

/// The port's loop `name` gives back the world's state alone, from an
/// iterator over a vector of `host_ty` that it is given and that state.
fn takes_each(port: &Port<'_>, name: &str, host_ty: &str) -> Option<()> {
    let d = port.defs.get(name)?;
    let [_, (_, iter), (_, state)] = d.params.as_slice() else {
        return None;
    };
    (*iter == format!("alloc.vec.into_iter.IntoIter {host_ty}")
        && d.ret == format!("Result {state}"))
    .then_some(())
}

/// The module of the definitions of `closings`, in the namespace `ns`.
pub(crate) fn module(imports: &[String], ns: &str, closings: &[Closing]) -> String {
    let mut out = String::new();
    for i in imports {
        let _ = writeln!(out, "import {i}");
    }
    let _ = write!(
        out,
        "\n/-! Generated by `achates equiv`; do not edit. What the theorems about\n\
         freeing a struct with each struct its backend keeps take. -/\n\n\
         namespace {ns}\n"
    );
    for c in closings {
        let _ = write!(out, "\n{}", c.definitions());
    }
    let _ = write!(out, "\nend {ns}\n");
    out
}

/// What the port's counterpart `r` of a freeing function is made of, when it
/// takes an `Option` of the struct (`host_ty`), closes the one it is given
/// with a function that calls each of `arms` where the member stands for it,
/// and hands the struct that gives back to a method of the world.
pub(crate) fn port_side(
    r: &Def,
    host_ty: &str,
    arms: &[&str],
    port: &Port<'_>,
) -> Option<PortSide> {
    let [(inst, class), (h, state), (s, ty)] = r.params.as_slice() else {
        return None;
    };
    let host = class.strip_suffix(&format!(" {state}"))?;
    if *ty != format!("Option {host_ty}") || r.ret != format!("Result {state}") {
        return None;
    }
    // match s with | none => ok h | some s1 =>
    //   let (h1, s2) ← <close> inst h s1
    //   inst.<free> h1 s2 partial_fixpoint
    let words: Vec<&str> = r.body.split_whitespace().collect();
    let body = words.join(" ");
    // It is one of a group of functions that call each other.
    let body = body.strip_suffix(" partial_fixpoint").unwrap_or(&body);
    let (_, some) = body.split_once(&format!("match {s} with | none => ok {h} | some "))?;
    let (given, rest) = some.split_once(" => let (")?;
    let (next, rest) = rest.split_once(", ")?;
    let (back, rest) = rest.split_once(") ← ")?;
    let (close, rest) = rest.split_once(&format!(" {inst} {h} {given} {inst}."))?;
    let free = rest.strip_suffix(&format!(" {next} {back}"))?;
    let close = format!("{}.{close}", port.root);
    let c = port.defs.get(&close)?;
    let call = lean::named_in(port.defs, &close, &c.body)
        .into_iter()
        .filter(|n| *n != close)
        .find(|n| {
            port.defs.get(n).is_some_and(|d| {
                let named = lean::named_in(port.defs, n, &d.body);
                arms.iter().all(|a| named.contains(*a))
            })
        })?;
    Some(PortSide {
        host: format!("{}.{host}", port.root),
        close,
        call,
        free: free.to_owned(),
    })
}

/// The last part of a dotted name.
fn short(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// `template` with each `@KEY@` of `vars` given its value.
fn fill(template: &str, vars: &[(&str, String)]) -> String {
    vars.iter().fold(template.to_owned(), |t, (key, value)| {
        t.replace(&format!("@{key}@"), value)
    })
}

/// What one struct takes: the relation of the struct, its bytes and blocks,
/// its talloc tree, and the backends of the functions that keep no struct.
const CLOSES: &str = "\
/-- What `@C@` takes of one @NAMED@ `v`, at the start of the block
`b`: the relation, whose regions all lie in the blocks `own`; a talloc tree
that `talloc_free` can free (`Equiv.TaTree`), in those blocks too, as is the
backend's record; the blocks `xs`, each an open context of the world's
(`Equiv.CtxAt`), that its closing function frees; and, where `@F@` is a
function of a backend that keeps no other @NAMED@, that backend's state. -/
def @CLOSES@ @TAKES@(m : Achates.Mem) (b : Nat)
    (v : @T@) (own : Nat → Prop) (xs : List Nat) : Prop :=
  @REL@ m (.obj b 0) v ∧
  @OWN@ m (.obj b 0) v ∧
  (∀ i, ¬ own i → ∀ (o : Int) (k : Nat), @APART@ m (.obj b 0) v (.obj i o) k) ∧
  Equiv.TaTree m b ∧
  (∀ i, Equiv.InTree m b i → own i) ∧
  (∀ q, Equiv.FieldIs m (.obj b 0) @SLOT@ Achates.Ptr q → Equiv.PtrIn own q) ∧
  (∀ x ∈ xs, Equiv.CtxAt m x)@LEAVES@ ∧
  (@NOENDS@xs = [])
";

/// The structs a struct's backend keeps.
const KEPT: &str = "
/-- The structs that the backend of the @NAMED@ at `p` keeps in its own
record and frees when it is closed, each a pointer and the port's value. -/
def @KEPT@ (m : Achates.Mem) (own : Nat → Prop) (p : Achates.Ptr)
    (v : @T@) (ks : List (Achates.Ptr × @T@)) : Prop :=
  match v.@F@ with
@KEEPERS@  | _ => ks = []
";

/// The struct and every struct kept under it.
const CHAIN: &str = "
/-- The @NAMED@ at `p` and each one it keeps, and those they keep, as
`@C@` frees them (`Equiv.Wraps`), or NULL for none. `rs` lists the first
block of each, the root of its talloc tree, the outermost first, and after
each the context its closing function frees. -/
def @CHAIN@ @TAKES@(m : Achates.Mem) (p : Achates.Ptr)
    (v : Option @T@) (rs : List Nat) : Prop :=
  match v with
  | none => p = .null ∧ rs = []
  | some v => ∃ us, Equiv.Wraps (@CLOSES@@A@) @KEPT@ m p v rs us
";

/// The freeing function's statement. The port frees with the world's method,
/// so that no call of it fails in the run is a hypothesis (`h_free`).
const FREE: &str = "\
/-- `@C@` and `@R@`. Shape: @SHAPE@. -/
theorem @THM@ @WORLD@(m : Achates.Mem) (@S@ : Achates.Ptr) \
(v_@S@ : Option @T@) (rs : List Nat) (h_@S@ : @CHAIN@@A@ m @S@ v_@S@ rs) \
(h_free : @R@ inst h v_@S@ = @R@ (Equiv.frees inst) h v_@S@) :
    Equiv.Equal (fun r m' y => Equiv.Freed m m' rs)
      (fun fuel => @C@ fuel @S@) m
      (@R@ inst h v_@S@) := by
  TACTIC
";

/// The statement of a closing function that calls the freeing one back: it
/// frees every tree but its own struct's.
const KEEPER: &str = "\
/-- `@C@` and `@R@`. Shape: @SHAPE@. -/
theorem @THM@ @WORLD@(m : Achates.Mem) (@S@ : Achates.Ptr) \
(v_@S@ : @T@) (rs : List Nat) (h_@S@ : @CHAIN@@A@ m @S@ (some v_@S@) rs) \
(h_@S@_@F@ : v_@S@.@F@ = .@V@) \
(h_free : @R@ inst h v_@S@ = @R@ (Equiv.frees inst) h v_@S@) :
    Equiv.Equal (fun r m' y => Equiv.Freed m m' rs.tail ∧ @REL@ m' @S@ y.2)
      (fun fuel => @C@ fuel @S@) m
      (@R@ inst h v_@S@) := by
  TACTIC
";

impl Closing {
    /// What the theorems take past the world itself: the world's names and
    /// the clients' callbacks, where a backend's state needs them.
    fn takes(&self) -> Vec<Takes> {
        self.arms
            .iter()
            .filter_map(|a| match a {
                Arm::Leaf(l) => l.backend.takes,
                Arm::Keeper(..) => None,
            })
            .collect()
    }

    /// The binders of [`Self::takes`], each followed by a space.
    fn takes_binders(&self) -> String {
        world::head_binders(None, &self.takes())
    }

    /// The names of [`Self::takes`], each after a space.
    fn takes_args(&self) -> String {
        let takes = self.takes();
        let mut out = String::new();
        for t in [Takes::Names, Takes::Callbacks] {
            if takes.contains(&t) {
                out.push(' ');
                out.push_str(t.arg());
            }
        }
        out
    }

    /// The theorem takes the registrations' callbacks.
    pub(crate) fn takes_callbacks(&self) -> bool {
        self.takes().contains(&Takes::Callbacks)
    }

    /// The closing function `c` that calls the freeing one back, with how
    /// its backend keeps its structs.
    pub(crate) fn keeper(&self, c: &str) -> Option<(&Link, &Keeps)> {
        self.arms.iter().find_map(|a| match a {
            Arm::Keeper(l, k) if l.c == c => Some((l.as_ref(), k)),
            _ => None,
        })
    }

    /// The closing functions with theorems of their own.
    pub(crate) fn leaves(&self) -> impl Iterator<Item = &Leaf> {
        self.arms.iter().filter_map(|a| match a {
            Arm::Leaf(l) => Some(l),
            Arm::Keeper(..) => None,
        })
    }

    /// The names of the three definitions, in the relations' namespace:
    /// `Closes_<tag>`, `Kept_<tag>` and `Chain_<theorem>`.
    fn names(&self) -> [String; 3] {
        let rel = &self.cycle.host.rel;
        let ns = rel.strip_suffix(short(rel)).unwrap_or_default();
        let tag = short(rel).strip_prefix("Rel_").unwrap_or_default();
        [
            format!("{ns}Closes_{tag}"),
            format!("{ns}Kept_{tag}"),
            self.cycle.chain.clone(),
        ]
    }

    /// The values the templates share.
    fn vars(&self) -> Vec<(&'static str, String)> {
        let host = &self.cycle.host;
        let [closes, kept, chain] = self.names();
        vec![
            ("T", host.rust.clone()),
            ("REL", host.rel.clone()),
            ("APART", host.apart.clone()),
            ("OWN", host.own.clone().unwrap_or_default()),
            ("NAMED", host.named.clone()),
            ("F", self.cycle.member.field.clone()),
            ("SLOT", self.slot.to_string()),
            ("BYTE", self.byte.to_string()),
            ("MAP", self.map.clone()),
            ("CLOSES", closes),
            ("KEPT", kept),
            ("CHAIN", chain),
            ("TAKES", self.takes_binders()),
            ("A", self.takes_args()),
            ("CLOSE", self.port.close.clone()),
            ("FREE", self.rust.clone()),
            ("CALL", self.port.call.clone()),
            ("DROP", self.port.free.clone()),
            ("HOST", self.port.host.clone()),
        ]
    }

    /// The statement `text` names one of the definitions.
    pub(crate) fn named_in(&self, text: &str) -> bool {
        self.names().iter().any(|n| text.contains(&format!("{n} ")))
    }

    /// The text of the three definitions.
    fn definitions(&self) -> String {
        let [closes, kept, chain] = self.names();
        let (mut leaves, mut no_ends) = (String::new(), String::new());
        for l in self.leaves() {
            let arg = l
                .backend
                .takes
                .map(|t| format!(" {}", t.arg()))
                .unwrap_or_default();
            let pred = format!("{}{arg} m (.obj b 0) v", l.backend.pred);
            let state = if l.ends {
                let _ = write!(no_ends, "v.@F@ ≠ .{} → ", l.variant);
                format!(
                    "∃ c, xs = [c] ∧\n    \
                     Equiv.FieldIs m (.obj b 0) @SLOT@ Achates.Ptr (.obj c 0) ∧ {pred}"
                )
            } else {
                pred
            };
            let _ = write!(leaves, " ∧\n  (v.@F@ = .{} → {state})", l.variant);
        }
        let mut keepers = String::new();
        for a in &self.arms {
            if let Arm::Keeper(l, k) = a {
                let kept = kept_by(l, k, "p", "v");
                let _ = writeln!(keepers, "  | .{} => {kept}", l.variant);
            }
        }
        let mut vars = vec![
            ("LEAVES", leaves),
            ("NOENDS", no_ends),
            ("KEEPERS", keepers),
            ("C", self.c_name().to_owned()),
        ];
        vars.extend(self.vars());
        // Each is named in the module's own namespace.
        let text = [(CLOSES, closes), (KEPT, kept), (CHAIN, chain)]
            .iter()
            .zip(["def @CLOSES@", "def @KEPT@", "def @CHAIN@"])
            .map(|((text, name), head)| text.replacen(head, &format!("def {}", short(name)), 1))
            .collect::<String>();
        fill(&text, &vars)
    }

    /// The freeing function's name in C, for the documentation.
    fn c_name(&self) -> &str {
        short(&self.cycle.dispatcher)
    }

    /// The binders of the world and of what the theorems take past it.
    fn world(&self) -> String {
        world::head_binders(Some(&self.port.host), &self.takes())
    }

    /// The statement of the freeing function, whose argument is `arg`.
    pub(crate) fn free_text(&self, thm: &str, arg: &str) -> String {
        self.text(FREE, thm, arg, (&self.cycle.dispatcher, &self.rust))
    }

    /// The statement of the closing function of `link`, whose argument is
    /// `arg`.
    pub(crate) fn keeper_text(&self, thm: &str, link: &Link, arg: &str) -> String {
        let text = self.text(KEEPER, thm, arg, (&link.c, &link.rust));
        fill(&text, &[("V", link.variant.clone())])
    }

    /// The statement `template` of the theorem `thm` of the C function and
    /// the Rust one `sides`.
    fn text(&self, template: &str, thm: &str, arg: &str, sides: (&str, &str)) -> String {
        let mut vars = vec![
            ("THM", thm.to_owned()),
            ("S", arg.to_owned()),
            ("C", sides.0.to_owned()),
            ("R", sides.1.to_owned()),
            ("SHAPE", shape(template == FREE)),
            ("WORLD", self.world()),
        ];
        vars.extend(self.vars());
        fill(template, &vars)
    }

    /// What the freeing function's theorem, or a closing one's, assumes, in
    /// words.
    pub(crate) fn preconditions(&self, arg: &str, link: Option<&Link>) -> Vec<String> {
        let named = &self.cycle.host.named;
        let [closes, _, chain] = self.names();
        let null = if link.is_some() {
            String::new()
        } else {
            format!("`{arg}` is NULL and `v_{arg}` is `none`, or ")
        };
        let mut out = vec![format!(
            "{null}`{arg}` points to a {named} that `{chain}` relates to `v_{arg}`, with each \
             {named} its backend keeps, and those they keep: each is the start of a talloc \
             allocation that `talloc_free` can free with everything under it (`Equiv.TaTree`: at \
             most one block under it has a destructor, `priv_destructor` of `stream_aes_ctr.c`, \
             with NULL or FFmpeg's AES state in its `aes`), runs on the backend its `{}` is of \
             (`{closes}`), and reads no block of the trees of the ones it keeps, nor does one of \
             two kept side by side read the other's; the `AVIOContext` of one on \
             `stream_lavf.c`'s backend is a block of the world's that only it points to \
             (`Equiv.CtxAt`), and is freed too; `rs` lists their first blocks and the contexts' \
             (`docs/research/struct-check/close_tree_check.c` checks the trees, the pointers \
             between them and the destructors on mpv's streams)",
            self.cycle.member.field
        )];
        if let Some(l) = link {
            out.push(format!(
                "`v_{arg}.{}` is `{}`",
                self.cycle.member.field, l.variant
            ));
        }
        out.push(format!(
            "no call of the world's `{}` fails in the port's run (`h_free`: the run is the same in \
             `Equiv.frees inst`, whose `{0}` returns the state it was given where that of `inst` \
             fails): the real one drops the entries of its tables that a struct's handles name, \
             and panics on a handle with no entry \
             (`docs/research/contract-check/stream_free_check.rs` checks that it returns)",
            self.port.free
        ));
        out
    }
}

/// The shape of the statement of the freeing function (`frees`) or of a
/// closing one, for the report.
pub(crate) fn shape(frees: bool) -> String {
    let (what, and) = if frees {
        ("a struct, or NULL, freed with", "")
    } else {
        ("a struct closed and", " freed")
    };
    format!("{what} each struct its backend keeps{and}, the port's outside world")
}

/// What `Kept_<tag>` says of the struct `v` at `p` whose backend keeps its
/// structs as `keeps` says, through the function of `link`; the proofs state
/// it again where they take it apart.
fn kept_by(link: &Link, keeps: &Keeps, p: &str, v: &str) -> String {
    let w = &link.wrapper;
    let (byte, inner) = (w.byte, &w.inner);
    let kids = match keeps {
        Keeps::One => format!("Equiv.OneKid m q {byte} w.{inner} ks"),
        Keeps::Each { count, .. } => {
            format!("Equiv.ArrayKids m own q {byte} {count} w.{inner}.val ks")
        }
    };
    format!(
        "∃ q w, {v}.{} = {} w ∧\n      Equiv.FieldIs m {p} {} Achates.Ptr q ∧ {kids}",
        w.field, w.ctor, w.slot
    )
}

#[cfg(test)]
#[path = "closing_tests.rs"]
mod tests;
