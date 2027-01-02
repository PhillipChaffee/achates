//! The closed theorems. The theorem of a function that calls a backend
//! through a stream's pointers takes a family of C functions for each
//! pointer (`FillFns`, `OpenFns` and the like) and assumes that each does
//! what the port's does (`AllFill`, `AllOpen`): the open theorem. The
//! library proves that of mpv's own functions (`io_all` in
//! `StreamEquiv/IoAll.lean`, `op_ends` in `StreamEquiv/OpAll.lean`) from
//! the contracts with libc, `FFmpeg` and the host. So each open theorem gives
//! one with mpv's functions in the families' place, which assumes only the
//! contracts: the closed theorem.
//!
//! What a closed theorem says and how it follows is read off the open one's
//! binders. There are four forms:
//!
//! * no family of `open`s: mpv's functions are `ioFill`, `ioSeek`, `ioSize`
//!   and `ioWrite`, and the contracts are those of `IoHost`;
//! * the same of a theorem for a world that goes on between calls
//!   ([`super::seen`]), whose contracts are those of `IoHostSeen`;
//! * with one: mpv's opens are `mpvOpens` and `mpvOpens2`, the contracts are
//!   those of `OpHost`, and the theorem takes that the C run ends (`RunEnds`),
//!   since with some options mpv's `open` does not;
//! * the same of a theorem for a world that goes on, whose contracts are those
//!   of `OpHostSeen`.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;

use anyhow::Result;

use super::chain::{binder_groups, bound};
use super::project::Project;
use super::prove::Goal;
use super::search::{CLoop, Reach};
use super::{cache, sha256};

/// What the name of a closed theorem adds to its open one's.
const SUFFIX: &str = "_closed";

/// What the name of a family's assumption adds where it is about a world
/// that goes on between calls. It takes the relation first.
const SEEN: &str = "Seen";

/// The hypotheses a closed theorem takes in place of the families'.
const HOST: &str = "h_host";
const ENDS: &str = "h_ends";

/// The name of the closed theorem of `open`.
pub(super) fn name(open: &str) -> String {
    format!("{open}{SUFFIX}")
}

/// Whether `theorem` is the name of a closed theorem.
pub(super) fn is_closed(theorem: &str) -> bool {
    theorem.ends_with(SUFFIX)
}

/// Which contracts a closed theorem assumes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Form {
    /// Those of the functions that read, seek and write.
    Io,
    /// The same in a world that goes on between calls.
    Seen,
    /// Those of the functions that open a stream as well.
    Op,
    /// The same in a world that goes on between calls.
    OpSeen,
}

impl Form {
    /// The form of a theorem that opens streams, and of one that goes on
    /// between calls.
    const fn of(opens: bool, goes_on: bool) -> Self {
        match (opens, goes_on) {
            (false, false) => Self::Io,
            (false, true) => Self::Seen,
            (true, false) => Self::Op,
            (true, true) => Self::OpSeen,
        }
    }

    /// Whether mpv's opens are among the functions.
    const fn opens(self) -> bool {
        matches!(self, Self::Op | Self::OpSeen)
    }

    /// The theorem of a function that opens streams, over mpv's opens.
    const fn closing(self) -> &'static str {
        match self {
            Self::Op => "op_closed",
            Self::OpSeen => "op_closed_seen",
            Self::Io | Self::Seen => "",
        }
    }

    /// The structure that holds the contracts.
    const fn host(self) -> &'static str {
        match self {
            Self::Io => "IoHost",
            Self::Seen => "IoHostSeen",
            Self::Op => "OpHost",
            Self::OpSeen => "OpHostSeen",
        }
    }

    /// What its structure takes before the world.
    const fn relation(self) -> &'static str {
        match self {
            Self::Seen | Self::OpSeen => " sees",
            Self::Io | Self::Op => "",
        }
    }

    /// The module that declares it, in the proofs' library.
    const fn module(self) -> &'static str {
        match self {
            Self::Io => "IoAll",
            Self::Seen => "IoAllSeen",
            Self::Op => "OpAll",
            Self::OpSeen => "OpAllSeen",
        }
    }
}

/// A closed theorem to prove.
#[derive(Debug, Clone)]
pub(super) struct Closed {
    /// The name of the theorem it closes.
    pub(super) open: String,
    /// The structure of contracts it assumes.
    pub(super) host: &'static str,
    /// It takes that the C run ends.
    pub(super) ends: bool,
    /// The theorem, or why the open one's binders do not give one.
    pub(super) goal: Result<Goal, String>,
}

/// One family of an open theorem: a C function for each backend.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Family {
    Fill,
    Seek,
    Size,
    Write,
    Open,
    Open2,
    Close,
}

impl Family {
    /// The family that a binder of the type `ty` stands for.
    fn of(ty: &str) -> Option<Self> {
        Some(match last(ty) {
            "FillFns" => Self::Fill,
            "SeekFns" => Self::Seek,
            "SizeFns" => Self::Size,
            "WriteFns" => Self::Write,
            "OpenFns" => Self::Open,
            "Open2Fns" => Self::Open2,
            "CloseFns" => Self::Close,
            _ => return None,
        })
    }

    /// mpv's own functions of this family.
    const fn own(self) -> &'static str {
        match self {
            Self::Fill => "ioFill",
            Self::Seek => "ioSeek",
            Self::Size => "ioSize",
            Self::Write => "ioWrite",
            Self::Open => "mpvOpens",
            Self::Open2 => "mpvOpens2",
            Self::Close => "mpvCloses",
        }
    }

    /// The instance of its member `f` that a run with the functions `xIo`,
    /// `xCl` and `xOp` behind the pointers calls.
    fn member(self, f: &str) -> String {
        match self {
            Self::Fill => {
                let mut c = f.chars();
                let head = c.next().map(char::to_uppercase).into_iter().flatten();
                format!("xIo.fill{}{}", head.collect::<String>(), c.as_str())
            }
            Self::Seek => format!("⟨xIo.seek .{f}⟩"),
            Self::Size => format!("⟨xIo.size .{f}⟩"),
            Self::Write => format!("⟨ioWrite .{f} fuel⟩"),
            Self::Open => format!("⟨xOp.opens .{f}⟩"),
            Self::Open2 => format!("⟨xOp.opens2 .{f}⟩"),
            Self::Close => format!("⟨xCl .{f}⟩"),
        }
    }
}

/// The last component of a dotted name.
fn last(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// The type of the binder `(x : T)`.
fn ty(binder: &str) -> Option<&str> {
    binder.strip_suffix(')')?.split_once(" : ").map(|(_, t)| t)
}

/// What the library file of a form declares: the classes of external
/// functions its theorems take, and the fields of its structure.
#[derive(Debug, Default)]
struct Declared {
    classes: Vec<String>,
    fields: BTreeSet<String>,
}

impl Declared {
    fn read(text: &str, structure: &str) -> Self {
        let mut out = Self::default();
        let mut variables = String::new();
        let mut taken = false;
        for l in text.lines() {
            taken = l.starts_with("variable ") || (taken && l.starts_with(' '));
            if taken {
                variables.push_str(l);
                variables.push('\n');
            }
        }
        for g in binder_groups(&variables) {
            if g.starts_with('[') && !out.classes.contains(&g) {
                out.classes.push(g);
            }
        }
        let Some((_, body)) = text
            .split_once(&format!("\nstructure {structure} "))
            .and_then(|(_, r)| r.split_once(" where\n"))
        else {
            return out;
        };
        for l in body.lines().take_while(|l| l.starts_with(' ')) {
            let field = l
                .strip_prefix("  ")
                .filter(|l| !l.starts_with(' '))
                .and_then(|l| l.split_once(" : "));
            if let Some((name, _)) = field {
                out.fields.insert(name.to_owned());
            }
        }
        out
    }
}

/// The closed theorems of a project whose library proves the families'
/// assumptions of mpv's functions.
#[derive(Debug)]
pub(super) struct Closer<'a> {
    project: &'a Project,
    io: Declared,
    seen: Declared,
    op: Declared,
    op_seen: Declared,
}

impl<'a> Closer<'a> {
    /// `None` for a project whose library has no such theorem.
    pub(super) fn load(project: &'a Project) -> Result<Option<Self>> {
        let dir = project.library_of_proofs();
        let read = |form: Form| -> Result<Option<Declared>> {
            let p = dir.join(form.module()).with_extension("lean");
            if !p.is_file() {
                return Ok(None);
            }
            Ok(Some(Declared::read(
                &crate::fsx::read_to_string(&p)?,
                form.host(),
            )))
        };
        let reads = (read(Form::Io)?, read(Form::Seen)?);
        let opens = (read(Form::Op)?, read(Form::OpSeen)?);
        let ((Some(io), Some(seen)), (Some(op), Some(op_seen))) = (reads, opens) else {
            return Ok(None);
        };
        Ok(Some(Self {
            project,
            io,
            seen,
            op,
            op_seen,
        }))
    }

    /// The closed theorems of those of `goals` that take a family.
    pub(super) fn close(&self, goals: &[Goal]) -> Vec<Closed> {
        goals.iter().filter_map(|g| self.closed(g)).collect()
    }

    fn closed(&self, open: &Goal) -> Option<Closed> {
        let st = Statement::read(open)?;
        let families = st.families();
        if families.is_empty() {
            return None;
        }
        let opens = families.iter().any(|(_, f)| *f == Family::Open);
        let form = Form::of(opens, st.goes_on());
        Some(Closed {
            open: open.name.clone(),
            host: form.host(),
            ends: form.opens(),
            goal: self.goal(open, &st, &families, form),
        })
    }

    fn goal(
        &self,
        open: &Goal,
        st: &Statement<'_>,
        families: &[(&str, Family)],
        form: Form,
    ) -> Result<Goal, String> {
        let own = |t: &str| with_own(t, families);
        let world = st.world().ok_or("no hypothesis names the world")?;
        let mut binders = Vec::new();
        let mut late = Vec::new();
        let mut args = Vec::new();
        for b in &st.binders {
            match self.taken(b, families, form)? {
                Taken::Class => {}
                Taken::Proved(proof) => args.push(proof),
                Taken::Kept(names) => {
                    binders.push(b.clone());
                    args.extend(names);
                }
                Taken::OfOwn(name) => {
                    late.push(own(b));
                    args.push(if form.opens() {
                        format!("(AsksRoom.of_runs {name} h_runs)")
                    } else {
                        name
                    });
                }
            }
        }
        let mut host = format!("{}{} {world} inst", form.host(), form.relation());
        if form.opens() {
            for (name, t) in OP_PARAMS {
                if !binders.iter().any(|b| bound(b) == Some(name)) {
                    binders.push(format!("({name} : {t})"));
                }
                let _ = write!(host, " {name}");
            }
        }
        binders.extend(self.classes(st, form));
        binders.push(format!("({HOST} : {host})"));
        binders.extend(late);
        let run = own(st.run);
        if form.opens() {
            binders.push(format!("({ENDS} : RunEnds {run} {})", st.mem));
        }
        let name = name(&open.name);
        let text = format!(
            "theorem {name} {} :\n    {} := by\n  TACTIC\n",
            binders.join(" "),
            own(st.claim)
        );
        let script = script(
            &format!("exact {} {}", open.name, args.join(" ")),
            &run,
            form,
        );
        let lib = self.project.proved_lib();
        let imports = vec![
            format!("{lib}.{}", form.module()),
            self.project.module(&open.name),
        ];
        Ok(Goal {
            name,
            text,
            unfold: Vec::new(),
            sources: self.sources(open, &imports),
            script: Some(script),
            transport: None,
            imports,
            prelude: None,
            aux: Some(format!(
                "{}attribute [local instance] fileWrite lavfWrite",
                crate::equiv::owned::OPEN
            )),
        })
    }

    /// What becomes of the binder `b` of an open statement.
    fn taken(&self, b: &str, families: &[(&str, Family)], form: Form) -> Result<Taken, String> {
        if b.starts_with('[') {
            return Ok(Taken::Class);
        }
        let (Some(name), Some(t)) = (bound(b), ty(b)) else {
            let names = b.strip_prefix('(').and_then(|b| b.split_once(" : "));
            return Ok(Taken::Kept(names.map(|(n, _)| n.to_owned())));
        };
        if let Some((_, f)) = families.iter().find(|(n, _)| *n == name) {
            // What opens is whatever `op_closed` hands the script.
            let open = matches!(f, Family::Open | Family::Open2);
            return Ok(Taken::Proved(if open { name } else { f.own() }.to_owned()));
        }
        if let Some(proof) = family_proof(t, form) {
            return Ok(Taken::Proved(match proof {
                FamilyProof::Term(p) => p,
                FamilyProof::Script => name.to_owned(),
            }));
        }
        if let Some(fact) = self.fact(name, form) {
            return Ok(Taken::Proved(format!("(by host_fact {fact})")));
        }
        if name.starts_with("contract_") {
            return Err(format!("`{}` has no `{name}`", form.host()));
        }
        Ok(if with_own(b, families) == b {
            Taken::Kept(Some(name.to_owned()))
        } else {
            Taken::OfOwn(name.to_owned())
        })
    }

    /// What the library declares of the functions that read, seek and write.
    const fn reads(&self, form: Form) -> &Declared {
        match form {
            Form::Seen | Form::OpSeen => &self.seen,
            Form::Io | Form::Op => &self.io,
        }
    }

    /// And of those that open a stream, for a form that has them.
    const fn opens(&self, form: Form) -> Option<&Declared> {
        match form {
            Form::Op => Some(&self.op),
            Form::OpSeen => Some(&self.op_seen),
            Form::Io | Form::Seen => None,
        }
    }

    /// The field of the form's structure that gives the hypothesis `name`.
    fn fact(&self, name: &str, form: Form) -> Option<String> {
        let io = &self.reads(form).fields;
        let (short, prefix) = match name.strip_prefix("contract_") {
            Some(s) => (s, "c_"),
            None if name.starts_with(ANSWERS) => (name, ""),
            None => (name.strip_prefix("h_")?, ""),
        };
        let short = ALIASES
            .iter()
            .find(|(n, _)| *n == short)
            .map_or(short, |(_, f)| f);
        let own = format!("{prefix}{short}");
        let Some(op) = self.opens(form) else {
            return io.contains(short).then(|| format!("{HOST}.{short}"));
        };
        if op.fields.contains(&own) {
            return Some(format!("{HOST}.{own}"));
        }
        io.contains(short).then(|| format!("{HOST}.io.{short}"))
    }

    /// The classes of external functions the closed theorem of `st` takes:
    /// the ones the form's theorems do, and the open theorem's others but
    /// for the `write_buffer`s, which are mpv's own.
    fn classes(&self, st: &Statement<'_>, form: Form) -> Vec<String> {
        let of = self.opens(form).unwrap_or_else(|| self.reads(form));
        let mut out = of.classes.clone();
        for b in &st.binders {
            let own = b.ends_with("_c_write_buffer]");
            let short = b.replace("[Achates.", "[");
            if b.starts_with('[') && !own && !out.contains(&short) {
                out.push(short);
            }
        }
        out
    }

    /// The digest of what the proof depends on besides its statement: the
    /// modules it imports, with the open theorem as it will be written.
    fn sources(&self, open: &Goal, imports: &[String]) -> String {
        let lib = self.project.proved_lib();
        let dir = self.project.library_of_proofs();
        let mut text = open.sources.clone();
        for p in cache::imported(&dir, &lib, imports).unwrap_or_default() {
            let name = p.strip_prefix(&dir).unwrap_or_else(|_| Path::new(""));
            let body = crate::fsx::read_to_string(&p).unwrap_or_default();
            let _ = writeln!(text, "{}\n{body}", name.display());
        }
        sha256::hex(text.as_bytes())
    }
}

/// How the search treats a closed theorem: its own script, at the loop
/// tier.
pub(super) fn reach() -> Reach {
    Reach {
        c_loop: CLoop::Template,
        ..Reach::default()
    }
}

/// The parameters of `OpHost` after the world and the host.
const OP_PARAMS: [(&str, &str); 6] = [
    ("dicts", "Ptr → Dict → Prop"),
    ("ents", "Ptr → Dict → Nat → Ptr → Prop"),
    ("young", "Ptr → Prop"),
    ("blank", "Ptr → Prop"),
    ("ciphers", "Ptr → rmpv_stream.aes.AvAes → Prop"),
    (
        "Live",
        "H → rmpv_stream.avio.AvioContext → Bool → I32 → Prop",
    ),
];

/// The hypotheses whose fields have another name.
const ALIASES: [(&str, &str); 3] = [
    ("ciphers", "ciphers_kept"),
    ("dicts", "no_opts"),
    ("lseek_lseek_set", "lseek"),
];

/// How the name starts of a hypothesis that a method of the port's world leaves
/// the world seen as it was ([`super::seen`]).
const ANSWERS: &str = "answers_";

/// What becomes of a binder of an open statement in the closed one.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Taken {
    /// A class of an external function: the form lists those it needs.
    Class,
    /// It is gone, and this proves it or stands for it.
    Proved(String),
    /// It stays as it is, under these names; an implicit one is not named.
    Kept(Option<String>),
    /// It speaks of a family, so it stays with mpv's functions in it, after
    /// the contracts.
    OfOwn(String),
}

/// The proof of a closed theorem from `applied`, the open one applied.
fn script(applied: &str, run: &str, form: Form) -> String {
    if !form.opens() {
        return applied.to_owned();
    }
    format!(
        "refine {} {HOST} (fun xIo xCl xOp => {}) ?_ ?_ {ENDS}\n\
         · intro n a a' b b' e e' ha hb he\n  \
         obtain ⟨hf, hs, hz⟩ := ha\n  \
         obtain ⟨h1, h2⟩ := he\n  \
         tree_fuel\n\
         · intro c1 c2 h_open h_runs\n  {applied}",
        form.closing(),
        over(run),
    )
}

/// Where the proof of a hypothesis about a family comes from.
#[derive(Debug, Clone, PartialEq, Eq)]
enum FamilyProof {
    /// The term that proves it.
    Term(String),
    /// The script, which gets it from `op_closed` under its own name.
    Script,
}

/// The proof of a hypothesis about a family, of the type `t`; `None` for a
/// hypothesis about anything else.
fn family_proof(t: &str, form: Form) -> Option<FamilyProof> {
    let (all, claim) = t.strip_prefix("∀ K d, ").map_or((false, t), |c| (true, c));
    if t.starts_with("∀ f s, ") && t.contains("FuelMono") {
        return Some(FamilyProof::Term("mpvCloses_mono".to_owned()));
    }
    let words = binder_groups(claim);
    let head = last(words.first()?);
    // The form for a world that goes on takes the relation first, and no world.
    let (family, goes_on) = head.strip_suffix(SEEN).map_or((head, false), |f| (f, true));
    let field = match family {
        "AllOpen" => return Some(FamilyProof::Script),
        "AllFill" => "fill",
        "AllSeek" => "seek",
        "AllSize" => "size.size",
        "AllStill" => "size.still",
        "AllWrite" => "write",
        _ => return None,
    };
    let (io_all, first) = if goes_on {
        ("io_all_seen", 4)
    } else {
        ("io_all", 3)
    };
    let inst = if !goes_on && field.starts_with("size.") {
        " inst"
    } else {
        ""
    };
    let host = if form.opens() {
        format!("{HOST}.io")
    } else {
        HOST.to_owned()
    };
    let (k, d) = (words.get(first)?, words.get(first + 1)?);
    let proof = format!("({io_all} _ {host} {k} {d}).{field}{inst}");
    Some(FamilyProof::Term(if all {
        format!("(fun K d => {proof})")
    } else {
        format!("({proof})")
    }))
}

/// `text` with mpv's own functions in place of the families.
fn with_own(text: &str, families: &[(&str, Family)]) -> String {
    let mut out = text.to_owned();
    for (name, f) in families {
        for sep in [" .", "."] {
            out = out.replace(&format!("⟨{name}{sep}"), &format!("⟨{}{sep}", f.own()));
        }
    }
    // The closes with the cycle through `free_stream` made, which is mpv's.
    out.replace(
        "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .",
        "mpvCloses .",
    )
    .replace("closeFns free_stream.cyc .", "mpvCloses .")
}

/// The run `run` (by its fuel) with the functions behind its pointers taken
/// from `xIo`, `xCl` and `xOp`.
fn over(run: &str) -> String {
    let mut out = run.to_owned();
    for f in [
        Family::Fill,
        Family::Seek,
        Family::Size,
        Family::Open,
        Family::Open2,
        Family::Close,
    ] {
        let sep = if f == Family::Fill { "." } else { " ." };
        let head = format!("⟨{}{sep}", f.own());
        let mut next = String::new();
        let mut rest = out.as_str();
        while let Some((before, after)) = rest.split_once(&head) {
            next.push_str(before);
            let Some((member, tail)) = after.split_once(" fuel⟩") else {
                next.push_str(&head);
                rest = after;
                continue;
            };
            next.push_str(&f.member(member));
            rest = tail;
        }
        next.push_str(rest);
        out = next;
    }
    out
}

/// An open theorem's statement, taken apart.
#[derive(Debug)]
struct Statement<'g> {
    binders: Vec<String>,
    /// `Equiv.Equal (relation) (run) memory (port)`.
    claim: &'g str,
    /// The C run, a function of the fuel, in its parentheses.
    run: &'g str,
    /// The memory it starts from.
    mem: &'g str,
}

impl<'g> Statement<'g> {
    fn read(goal: &'g Goal) -> Option<Self> {
        let head = format!("theorem {} ", goal.name);
        // What stands before it (`open .. in`) is no part of it.
        let (_, st) = goal.text.split_once(head.as_str())?;
        let (st, _) = st.split_once(" := by\n")?;
        let (binders, claim) = st.split_once(" :\n")?;
        let claim = claim.trim();
        let args = claim.strip_prefix("Equiv.Equal ")?;
        let (_, after) = group(args)?;
        let (run, after) = group(after)?;
        let mem = after.split_whitespace().next()?;
        Some(Self {
            binders: binder_groups(binders),
            claim,
            run,
            mem,
        })
    }

    /// The binders that are families, by name.
    fn families(&self) -> Vec<(&str, Family)> {
        self.binders
            .iter()
            .filter_map(|b| Some((bound(b)?, Family::of(ty(b)?)?)))
            .collect()
    }

    /// Whether the theorem is for a world that goes on between calls: an
    /// assumption about a family says so.
    fn goes_on(&self) -> bool {
        let head = |b: &String| ty(b).and_then(|t| binder_groups(t).into_iter().next());
        self.binders
            .iter()
            .filter_map(head)
            .any(|h| last(&h).starts_with("All") && h.ends_with(SEEN))
    }

    /// The world the families' hypotheses name.
    fn world(&self) -> Option<String> {
        self.binders.iter().find_map(|b| {
            let t = ty(b)?;
            let words = binder_groups(t.strip_prefix("∀ K d, ").unwrap_or(t));
            let head = last(words.first()?);
            let at = if head.ends_with(SEEN) { 3 } else { 2 };
            head.starts_with("All").then(|| words.get(at).cloned())?
        })
    }
}

/// The group in parentheses at the start of `s`, and what follows it.
fn group(s: &str) -> Option<(&str, &str)> {
    let s = s.trim_start();
    let mut depth = 0usize;
    for (i, c) in s.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return s.split_at_checked(i + 1);
                }
            }
            _ if depth == 0 => return None,
            _ => {}
        }
    }
    None
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::{
        Closer, Declared, FamilyProof, Form, Statement, family_proof, group, over, with_own,
    };
    use crate::equiv::project::Project;
    use crate::equiv::prove::Goal;
    use std::path::Path;

    const IO: &str = "\nstructure IoHost {H : Type} (wd : World)\n  [Stream.Ext.read] : Prop where\n  \
                      read : A Stream.Ext.read.call\n  /-- No key. -/\n  keyed : ∀ a,\n    B a\n\n\
                      section\nvariable [Stream.Ext.read] [Stream.Ext.poll]\n  [Stream.Ext.lseek]\n\
                      theorem f : True := trivial\n";
    const OP: &str = "\nstructure OpHost (wd : World) : Prop where\n  io : IoHost wd inst\n  \
                      free : F inst\n  c_av_free : Either\n\nvariable [Adjacency] [Stream.Ext.av_free]\n";

    fn goal(text: &str) -> Goal {
        Goal {
            name: "f".into(),
            text: text.into(),
            unfold: Vec::new(),
            sources: String::new(),
            script: None,
            transport: None,
            imports: Vec::new(),
            prelude: None,
            aux: None,
        }
    }

    fn closer(project: &Project) -> Closer<'_> {
        Closer {
            project,
            io: Declared::read(IO, "IoHost"),
            seen: Declared::read(&IO.replace("IoHost", "IoHostSeen"), "IoHostSeen"),
            op: Declared::read(OP, "OpHost"),
            op_seen: Declared::read(
                "\nstructure OpHostSeen (sees : R) (wd : World) : Prop where\n  io : IoHostSeen sees wd inst\n  \
                 c_av_free : Both\n  c_talloc_free : Kept\n  answers_global_log : Left\n\n\
                 variable [Adjacency] [Stream.Ext.open]\n",
                "OpHostSeen",
            ),
        }
    }

    #[test]
    fn the_classes_and_fields_of_a_library_are_read() {
        let d = Declared::read(IO, "IoHost");
        assert_eq!(
            d.classes,
            [
                "[Stream.Ext.read]",
                "[Stream.Ext.poll]",
                "[Stream.Ext.lseek]"
            ]
        );
        assert_eq!(d.fields.into_iter().collect::<Vec<_>>(), ["keyed", "read"]);
    }

    #[test]
    fn a_reader_takes_mpvs_functions_and_the_contracts() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("equiv");
        let project = Project::sample(&dir);
        let g = goal(
            "theorem f (inst : Host H) (m : Mem) (wd : World) (K : Nat → Prop) (d : Nat) \
             [Stream.Ext.Stream_Stream_file_c_write_buffer] [Stream.Ext.read] (contract_read : A x) \
             (c_fill : FillFns) (h_fill : AllFill Stream.Statics.init wd K d inst c_fill) \
             (h_alloc : Room (fun fuel => @g ⟨c_fill.bs fuel⟩ fuel) m) :\n    \
             Equiv.Equal (fun r m' y => P r) (fun fuel => @g ⟨c_fill.bs fuel⟩ fuel) m\n    (port inst) := by\n  TACTIC\n",
        );
        let c = closer(&project).close(&[g]).remove(0);
        assert_eq!((c.host, c.ends), ("IoHost", false));
        let g = c.goal.expect("a closed theorem");
        assert_eq!(
            g.text,
            "theorem f_closed (inst : Host H) (m : Mem) (wd : World) (K : Nat → Prop) (d : Nat) \
             [Stream.Ext.read] [Stream.Ext.poll] [Stream.Ext.lseek] (h_host : IoHost wd inst) \
             (h_alloc : Room (fun fuel => @g ⟨ioFill.bs fuel⟩ fuel) m) :\n    \
             Equiv.Equal (fun r m' y => P r) (fun fuel => @g ⟨ioFill.bs fuel⟩ fuel) m\n    (port inst) := by\n  TACTIC\n"
        );
        assert_eq!(
            g.script.as_deref(),
            Some(
                "exact f inst m wd K d (by host_fact h_host.read) ioFill \
                 ((io_all _ h_host K d).fill) h_alloc"
            )
        );
    }

    #[test]
    fn a_reader_in_a_world_that_goes_on_takes_how_it_is_seen() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("equiv");
        let project = Project::sample(&dir);
        let g = goal(
            "theorem f (inst : Host H) (h : H) (sees : Nat → H → Prop) (m : Mem) (h_sees : sees m.world h) \
             (wd : World) (K : Nat → Prop) (d : Nat) [Stream.Ext.read] (contract_read : A x) \
             (c_fill : FillFns) (h_fill : AllFillSeen sees Stream.Statics.init wd K d inst c_fill) :\n    \
             Equiv.Equal (fun r m' y => P r) (fun fuel => @g ⟨c_fill.bs fuel⟩ fuel) m\n    (port inst) := by\n  TACTIC\n",
        );
        let c = closer(&project).close(&[g]).remove(0);
        assert_eq!((c.host, c.ends), ("IoHostSeen", false));
        let g = c.goal.expect("a closed theorem");
        assert!(
            g.text.contains(
                "(h_sees : sees m.world h) (wd : World) (K : Nat → Prop) (d : Nat) [Stream.Ext.read] \
                 [Stream.Ext.poll] [Stream.Ext.lseek] (h_host : IoHostSeen sees wd inst) :\n"
            ),
            "{}",
            g.text
        );
        assert_eq!(
            g.script.as_deref(),
            Some(
                "exact f inst h sees m h_sees wd K d (by host_fact h_host.read) ioFill \
                 ((io_all_seen _ h_host K d).fill)"
            )
        );
    }

    #[test]
    fn an_opener_takes_that_the_run_ends() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("equiv");
        let project = Project::sample(&dir);
        let g = goal(
            "theorem f (inst : Host H) (names : N) (h_free : F inst) (c1 : OpenFns) (c2 : Open2Fns) \
             (h_open : AllOpen Stream.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (m : Mem) \
             (contract_av_free : A y) :\n    \
             Equiv.Equal (fun r m' y => P r) (fun fuel => @g ⟨c1 .NullOpenS fuel⟩ ⟨closeFns free_stream.cyc .CbClose fuel⟩ fuel) m\n    \
             (port inst) := by\n  TACTIC\n",
        );
        let c = closer(&project).close(&[g]).remove(0);
        assert_eq!((c.host, c.ends), ("OpHost", true));
        let g = c.goal.expect("a closed theorem");
        assert!(g.text.contains(
            "[Adjacency] [Stream.Ext.av_free] (h_host : OpHost ⟨names, cbs, keys⟩ inst dicts ents young blank ciphers Live) \
             (h_ends : RunEnds (fun fuel => @g ⟨mpvOpens .NullOpenS fuel⟩ ⟨mpvCloses .CbClose fuel⟩ fuel) m) :\n"
        ));
        let script = g.script.unwrap_or_default();
        assert!(script.contains(
            "(fun xIo xCl xOp => (fun fuel => @g ⟨xOp.opens .NullOpenS⟩ ⟨xCl .CbClose⟩ fuel))"
        ));
        assert!(script.ends_with(
            "exact f inst names (by host_fact h_host.free) c1 c2 h_open m (by host_fact h_host.c_av_free)"
        ));
    }

    #[test]
    fn an_opener_in_a_world_that_goes_on_takes_the_contracts_of_that_world() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("equiv");
        let project = Project::sample(&dir);
        let g = goal(
            "theorem f (inst : Host H) (h : H) (sees : Nat → H → Prop) (h_size : ∀ K d, \
             AllStillSeen sees Stream.Statics.init ⟨names, cbs, keys⟩ K d inst cz) (cz : SizeFns) (c1 : OpenFns) (c2 : Open2Fns) \
             (h_open : AllOpenSeen sees Stream.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (m : Mem) (contract_read : A x) \
             (contract_av_free : A y) (contract_talloc_free : K) (answers_global_log : L) :\n    \
             Equiv.Equal (fun r m' y => P r) (fun fuel => @g ⟨c1 .NullOpenS fuel⟩ ⟨cz .BsGetSize fuel⟩ fuel) m\n    \
             (port inst) := by\n  TACTIC\n",
        );
        let c = closer(&project).close(&[g]).remove(0);
        assert_eq!((c.host, c.ends), ("OpHostSeen", true));
        let g = c.goal.expect("a closed theorem");
        assert!(
            g.text.contains(
                "[Adjacency] [Stream.Ext.open] (h_host : OpHostSeen sees ⟨names, cbs, keys⟩ inst dicts ents young blank ciphers Live) \
                 (h_ends : RunEnds"
            ),
            "{}",
            g.text
        );
        let script = g.script.unwrap_or_default();
        assert!(script.starts_with("refine op_closed_seen h_host "));
        assert!(
            script.ends_with(
                "exact f inst h sees (fun K d => (io_all_seen _ h_host.io K d).size.still) ioSize c1 c2 h_open m \
                 (by host_fact h_host.io.read) (by host_fact h_host.c_av_free) (by host_fact h_host.c_talloc_free) \
                 (by host_fact h_host.answers_global_log)"
            ),
            "{script}"
        );
    }

    #[test]
    fn an_opened_namespace_and_a_binder_of_two_names_are_carried() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("equiv");
        let project = Project::sample(&dir);
        let g = goal(
            "open A in\ntheorem f (up cp : Ptr) {o : Nat} (cz : B.SizeFns) \
             (h_size : B.AllSize Stream.Statics.init wd K d inst cz) :\n    \
             Equiv.Equal (R) (fun fuel => @g ⟨B.closeFns B.free_stream.cyc .CbClose fuel⟩ fuel up cp) m\n    (r) := by\n  TACTIC\n",
        );
        let c = closer(&project).close(&[g]).remove(0);
        let g = c.goal.expect("a closed theorem");
        assert!(
            g.text
                .starts_with("theorem f_closed (up cp : Ptr) {o : Nat} [")
        );
        assert_eq!(
            g.script.as_deref(),
            Some("exact f up cp ioSize ((io_all _ h_host K d).size.size inst)")
        );
        let name = "Equiv.StreamGen";
        let qualified = format!("⟨{name}.closeFns {name}.free_stream.cyc .CbClose fuel⟩");
        assert_eq!(with_own(&qualified, &[]), "⟨mpvCloses .CbClose fuel⟩");
    }

    #[test]
    fn a_contract_the_library_lacks_is_named() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("equiv");
        let project = Project::sample(&dir);
        let g = goal(
            "theorem f (c_get : SizeFns) (h_size : AllSize Stream.Statics.init wd K d inst c_get) \
             (contract_open : A) :\n    Equiv.Equal (R) (C) m (r) := by\n  TACTIC\n",
        );
        let c = closer(&project).close(&[g]).remove(0);
        assert_eq!(
            c.goal.err().as_deref(),
            Some("`IoHost` has no `contract_open`")
        );
        // A theorem without a family has nothing to close.
        let g = goal("theorem f (m : Mem) :\n    Equiv.Equal (R) (C) m (r) := by\n  TACTIC\n");
        assert!(Statement::read(&g).is_some());
        assert!(closer(&project).close(&[g]).is_empty());
    }

    #[test]
    fn a_family_gives_way_to_mpvs_functions_and_these_to_any() {
        use super::Family;
        let own = with_own(
            "⟨cf.aesCtr fuel⟩ ⟨cz .BsGetSize fuel⟩ cf cz",
            &[("cf", Family::Fill), ("cz", Family::Size)],
        );
        assert_eq!(own, "⟨ioFill.aesCtr fuel⟩ ⟨ioSize .BsGetSize fuel⟩ cf cz");
        assert_eq!(over(&own), "xIo.fillAesCtr ⟨xIo.size .BsGetSize⟩ cf cz");
        assert_eq!(Form::Op.host(), "OpHost");
    }

    #[test]
    fn a_group_ends_where_its_first_parenthesis_closes() {
        assert_eq!(group(" (a (b) c) (d)"), Some(("(a (b) c)", " (d)")));
        for s in ["a (b)", "(a (b)", ") (a)", ""] {
            assert_eq!(group(s), None, "{s}");
        }
    }

    #[test]
    fn the_fuel_of_a_family_grows_by_a_lemma() {
        let of = |t: &str| family_proof(t, Form::Io);
        let lemma = Some(FamilyProof::Term("mpvCloses_mono".to_owned()));
        assert_eq!(of("∀ f s, Equiv.FuelMono (c f s)"), lemma);
        assert_eq!(of("∀ f s, Equiv.Other (c f s)"), None);
        assert_eq!(of("∀ f, Equiv.FuelMono (c f)"), None);
    }
}
