//! The templates for functions that read one node of a tagged tree off a
//! text (mpv's JSON reader, `misc/json.c`): the C side takes the node to
//! write and a pointer to its cursor, both of which it writes, and may
//! overwrite bytes of the text (it ends strings in place); the port takes
//! the text as a slice and the position, and returns all three.
//!
//! The statement is the same for each of them (`Equiv.Read.Gives`,
//! `Equiv/Read.lean`), so that a reader's theorem is the step of the
//! reader that calls it. A tactic is chosen by the steps of the C side.

use std::fmt::Write as _;

use super::lean::Def;
use super::tree::Tree;

/// The library module of the statement, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Read", "Equiv/Read.lean");

/// The library module of the readers' steps, and its file.
pub(crate) const STEPS: (&str, &str) = ("Equiv.SimRead", "Equiv/SimRead.lean");

/// The shape of the theorem, for the report.
pub(crate) const SHAPE: &str =
    "output node and cursor arguments, a node of a tagged tree read off a text";

/// What a reader's theorem takes besides the node, the cursor and the text.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct More {
    /// The reader makes strings with escapes: the initialiser of the C
    /// side's static objects, and the port's function that reads escapes.
    pub(crate) escapes: Option<(String, String)>,
    /// The reader reads any value, of at most the depth of this parameter.
    pub(crate) depth: Option<String>,
}

impl More {
    /// The nodes the reader makes, as the tree's relation takes them.
    pub(crate) fn made(&self) -> &'static str {
        if self.depth.is_some() { VALUE } else { STRING }
    }
}

/// A node of any variant, and a string's.
pub(crate) const VALUE: &str = "fun _ => True";
pub(crate) const STRING: &str = "fun v => ∃ x, v = .String x";

/// `errno`'s word, as a statement binds it.
pub(crate) const ERRNO: &str = "p_errno";

/// What the names of one pair are.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Names {
    /// The namespace of the generated relations: `Equiv.Gen`.
    pub(crate) ns: String,
    /// The C function and the port's, by full name.
    pub(crate) c_fn: String,
    pub(crate) r_fn: String,
    /// The C parameters: the talloc parent, the node written and the
    /// pointer to the cursor.
    pub(crate) parent: String,
    pub(crate) dst: String,
    pub(crate) src: String,
}

/// Whether the port's function `r_def` reads a node of the type `rust_ty`
/// off a text: it takes the node, the text and the position, and gives
/// all three back after the truth of the read.
pub(crate) fn reads(r_def: &Def, rust_ty: &str) -> bool {
    let tys: Vec<&str> = r_def.params.iter().map(|(_, ty)| ty.as_str()).collect();
    matches!(tys.as_slice(), [a, "Slice Std.U8", "Std.Usize"] if *a == rust_ty)
        && r_def.ret == format!("Result (Std.I32 × {rust_ty} × (Slice Std.U8) × Std.Usize)")
}

/// Whether the port's function `r_def` reads any value of the type
/// `rust_ty`: as [`reads`], and it takes the depth that a value may have.
pub(crate) fn reads_value(r_def: &Def, rust_ty: &str) -> bool {
    let Some(((_, depth), rest)) = r_def.params.split_last() else {
        return false;
    };
    let cut = Def {
        params: rest.to_vec(),
        ..r_def.clone()
    };
    depth == "Std.I32" && reads(&cut, rust_ty)
}

/// The C parameters of a reader of any value: those of [`params`], and the
/// depth.
pub(crate) fn value_params(
    c_def: &Def,
    tree: &Tree,
) -> Result<(String, String, String, String), String> {
    let Some(((depth, ty), rest)) = c_def.params.split_last() else {
        return Err("a reader of values that takes nothing".to_owned());
    };
    if ty != "I32" {
        return Err("a reader of values whose last argument is no depth".to_owned());
    }
    let cut = Def {
        params: rest.to_vec(),
        ..c_def.clone()
    };
    let (parent, dst, src) = params(&cut, tree)?;
    Ok((parent, dst, src, depth.clone()))
}

/// The C parameters of a reader, the talloc parent, the node and the
/// cursor; or why the template does not take `c_def` and `tree`.
pub(crate) fn params(c_def: &Def, tree: &Tree) -> Result<(String, String, String), String> {
    let params: Vec<(&str, &str)> = c_def
        .params
        .iter()
        .filter(|(_, ty)| ty != "Nat")
        .map(|(n, ty)| (n.as_str(), ty.as_str()))
        .collect();
    let [(parent, "Ptr"), (dst, "Ptr"), (src, "Ptr")] = params.as_slice() else {
        return Err(
            "a reader of a tagged tree's node whose C side does not take the talloc parent, \
             the node and the cursor"
                .to_owned(),
        );
    };
    if c_def.ret != "M I32" {
        return Err("a reader of a tagged tree's node whose C side returns no `int`".to_owned());
    }
    let laid = (tree.size, tree.align, tree.kind_at, tree.kind_ty.as_str());
    if laid != (16, 8, 8, "U32") {
        return Err(
            "a reader of a tagged tree's node that is laid out other than the library's \
             (`Equiv/SimRead.lean`)"
                .to_owned(),
        );
    }
    Ok(((*parent).to_owned(), (*dst).to_owned(), (*src).to_owned()))
}

/// What the theorem assumes, in words, for the report.
pub(crate) fn preconditions(tree: &Tree, n: &Names, more: &More) -> Vec<String> {
    let (p, d, s) = (&n.parent, &n.dst, &n.src);
    let mut out = vec![
        format!("`{p}` is NULL or the start of a live talloc allocation (`Equiv.TallocParent`)"),
        format!(
            "`{d}` points to room for a node: {} bytes of a live object of the memory at the \
             call that may be written, aligned to {} (`Equiv.Host.Writable`)",
            tree.size, tree.align
        ),
        format!(
            "`{s}` points to a pointer that may be written, `pos_{s}` bytes into live memory \
             that holds the bytes of `s_{s}` and then a NUL, at most at the NUL; the bytes of \
             `s_{s}` may be written, and are fewer than `Equiv.allocBound` (2^20)"
        ),
        format!(
            "the node at `{d}`, the pointer at `{s}` and the text with its NUL lie apart from \
             each other (`Equiv.ApartAt`)"
        ),
    ];
    if let Some((_, reader)) = &more.escapes {
        out.push(
            "the memory at the call holds the static objects and string literals the C side \
             reads, as `Statics.init` allocates them (`Equiv.StaticsReady`)"
                .to_owned(),
        );
        out.push(format!(
            "`{d}`, `{s}` and the text are none of the program's static objects \
             (`Equiv.NotStatic`)"
        ));
        out.push(format!(
            "the port's `{reader}` gives fewer than 2 MiB for each string with an escape that is \
             no longer than the text (`Equiv.Read.EscapeRoom`)"
        ));
    }
    if more.depth.is_some() {
        out.push(format!(
            "`{ERRNO}` is the address of `errno`, an `int` that may be written, no static object \
             of the program, and apart from `{d}`, `{s}` and the text"
        ));
    }
    out
}

/// The statement of the theorem `thm`, with `TACTIC` where the proof goes.
pub(crate) fn statement(thm: &str, tree: &Tree, n: &Names, more: &More) -> String {
    let (p, d, s) = (&n.parent, &n.dst, &n.src);
    let (size, align, rust) = (tree.size, tree.align, &tree.rust);
    let text = format!("(.obj b_{s} o_{s})");
    let (mut first, mut heaps) = (String::new(), String::new());
    let mut layout = "";
    if let Some((init, reader)) = &more.escapes {
        layout = "[Achates.Adjacency] ";
        first = format!("(h_statics : Equiv.StaticsReady {init} m) ");
        heaps = format!(
            " (h_{d}_heap : Equiv.NotStatic {init} {d}) (h_{s}_heap : Equiv.NotStatic {init} {s}) \
             (h_{s}_text_heap : Equiv.NotStatic {init} {text}) \
             (h_{s}_room : Equiv.Read.EscapeRoom {reader} s_{s}.length)"
        );
    }
    let (mut args, mut port, mut written) = (String::new(), String::new(), String::new());
    if let (Some(depth), Some((init, _))) = (&more.depth, &more.escapes) {
        let err = ERRNO;
        let _ = write!(
            heaps,
            " ({depth} : Achates.I32) ({err} : Achates.Ptr) (h_{err} : Equiv.Host.Writable m {err} 4 4) \
             (h_{err}_heap : Equiv.NotStatic {init} {err}) \
             (h_{err}_{d} : Equiv.ApartAt {err} 4 {d} {size}) (h_{err}_{s} : Equiv.ApartAt {err} 4 {s} 8) \
             (h_{err}_text : Equiv.ApartAt {err} 4 {text} (s_{s}.length + 1))"
        );
        args = format!(" {depth}");
        port = format!(" (Equiv.i32 {depth})");
        written = format!("({err}, 4)");
    }
    format!(
        "/-- `{c}` and `{r}`. Shape: {SHAPE}. -/\n\
         theorem {thm} {layout}(m : Achates.Mem) {first}({p} : Achates.Ptr) \
         (h_{p} : Equiv.TallocParent m {p}) ({d} : Achates.Ptr) \
         (h_{d} : Equiv.Host.Writable m {d} {size} {align}) (v_{d} : {rust}) \
         ({s} : Achates.Ptr) (b_{s} : Nat) (o_{s} : Int) \
         (s_{s} : Aeneas.Std.Slice Aeneas.Std.U8) (pos_{s} : Aeneas.Std.Usize) \
         (h_{s}_str : Equiv.IsCStr m {text} s_{s}) (h_{s}_pos : pos_{s}.val ≤ s_{s}.length) \
         (h_{s}_small : s_{s}.length < Equiv.allocBound) \
         (h_{s} : Equiv.FieldIs m {s} 0 Achates.Ptr (.obj b_{s} (o_{s} + (pos_{s}.val : Int)))) \
         (h_{s}_slot : Equiv.Host.Writable m {s} 8 8) \
         (h_{s}_text : Equiv.Host.Writable m {text} s_{s}.length 1) \
         (h_{s}_apart : Equiv.ApartAt {s} 8 {text} (s_{s}.length + 1)) \
         (h_{d}_{s} : Equiv.ApartAt {d} {size} {s} 8) \
         (h_{d}_text : Equiv.ApartAt {d} {size} {text} (s_{s}.length + 1)){heaps} :\n    \
         Equiv.Equal (Equiv.Read.Gives ({holds}) {size} {align} m {d} {s} b_{s} o_{s} \
         s_{s} pos_{s} [{written}])\n      \
         (fun fuel => {c} fuel {p} {d} {s}{args}) m\n      \
         ({r} v_{d} s_{s} pos_{s}{port}) := by\n  TACTIC\n",
        holds = made(tree, &n.ns, more.made()),
        c = n.c_fn,
        r = n.r_fn,
    )
}

/// The relation of a node of the tree that `made` holds of.
pub(crate) fn made(tree: &Tree, ns: &str, made: &str) -> String {
    format!("Equiv.Tree.Holds ({ns}.{} ({made}))", tree.rel())
}

/// A callee's theorem, as a tactic names it: its name, the port's
/// function, and what a test of the port's function on a byte unfolds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Callee {
    pub(crate) name: String,
    /// The C function, by full name.
    pub(crate) c: String,
    pub(crate) rust: String,
    pub(crate) unfold: Vec<String>,
}

/// A template: the steps of the C sides it takes, and its tactic's call.
struct Reader {
    ops: &'static str,
    tactic: fn(&Site<'_>) -> Option<String>,
}

/// What a tactic's call names.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Site<'a> {
    pub(crate) tree: &'a Tree,
    pub(crate) names: &'a Names,
    pub(crate) more: &'a More,
    /// The callees' theorems, in the order of their first call.
    pub(crate) callees: &'a [Callee],
    /// The loops of the port's own side, the callees' left out.
    pub(crate) loops: &'a [String],
}

const READERS: [Reader; 2] = [
    Reader {
        ops: READ_NAME,
        tactic: read_name,
    },
    Reader {
        ops: READ_QUOTED,
        tactic: read_quoted,
    },
];

/// Whether a C side of the steps `ops` reads a string with escapes.
pub(crate) fn quoted(ops: &[String]) -> bool {
    READ_QUOTED.split_whitespace().eq(ops.iter())
}

/// What the reader of a name does: a test of its first byte and a second
/// one; the loop over its bytes with two tests; a space ends it in place,
/// and anything else has it copied; then the node's tag and its string.
const READ_NAME: &str = "let let let Mem.load let Mem.load Mem.load call let if!= Mem.load \
    Mem.load set!= if return loop Mem.load Mem.load call let if!= Mem.load Mem.load set== \
    break-if Mem.load Ptr.add Mem.store Mem.load Mem.load if== Mem.load let Mem.store Mem.load \
    Ptr.add Mem.store else Mem.load Ptr.diff Talloc.ta_xstrndup set Ptr.add let Mem.store \
    Mem.store return";

/// The call of `sim_read_name`: the callees are the test of the first
/// byte and that of each next one; the port has the loop once for each of
/// its two tests of the first byte.
fn read_name(site: &Site<'_>) -> Option<String> {
    let (tree, names) = (site.tree, site.names);
    let [first, next] = site.callees else {
        return None;
    };
    let (p, d, s, port) = (&names.parent, &names.dst, &names.src, &names.r_fn);
    Some(format!(
        "sim_read_name {port} {port}_loop0 {port}_loop1 parent h_{p} slot h_{d} cursor h_{s}_slot h_{s} \
         text h_{s}_text h_{s}_str at_ h_{s}_pos small h_{s}_small apart h_{s}_apart h_{d}_{s} \
         h_{d}_text first h_{} next h_{} {} (by simp [{}]) node {}.{} names {p} s_{s} b_{s} \
         o_{s} pos_{s}\n",
        first.name,
        next.name,
        next.rust,
        next.unfold.join(", "),
        names.ns,
        tree.rel(),
    ))
}

/// The library module of the reader of a quoted string, and its file.
pub(crate) const QUOTED: (&str, &str) = ("Equiv.ReadEscape", "Equiv/ReadEscape.lean");

/// What the reader of a quoted string does: the quote taken; the loop to the
/// closing one, over escaped ones; the string ended in place; and where it
/// has an escape, two `struct bstr`s, one of the string and an empty one that
/// the function that reads escapes appends to; then the node's tag and its
/// string.
const READ_QUOTED: &str = "Mem.alloca Mem.alloca do let let let call if return Mem.load let let let loop Ptr.add \
    Mem.load let if!= Ptr.add Mem.load set!= break-if Ptr.add Mem.load if== let set \
    Ptr.add Mem.load let if== Ptr.add Mem.load set== if let Ptr.add set let Ptr.add set \
    Ptr.add Mem.load if!= return Ptr.add let Mem.store Ptr.add Mem.store if Mem.store \
    Ptr.add Mem.zero call Mem.storeAgg call if return Mem.load set Ptr.add let Mem.store \
    Mem.store return Mem.popFrame pure";

/// The call of `sim_read_quoted`: the callees are the function that takes a
/// byte, the one that makes a `struct bstr` of a C string, and the one that
/// reads escapes, whose theorem gives what the tactic asks of it
/// (`Equiv.Read.escapeSpec_of`).
fn read_quoted(site: &Site<'_>) -> Option<String> {
    let (tree, names) = (site.tree, site.names);
    let ([eat, view, escape], [scan]) = (site.callees, site.loops) else {
        return None;
    };
    let (init, reader) = site.more.escapes.as_ref()?;
    let (p, d, s, port) = (&names.parent, &names.dst, &names.src, &names.r_fn);
    Some(format!(
        "have mono : ∀ ctx d s, Equiv.FuelMono fun fuel => {c} fuel ctx d s := by\n  \
         intro ctx d s\n  fuel_mono\n\
         have esc : Equiv.Read.EscapeSpec {init} {c} {reader} := by\n  \
         apply Equiv.Read.escapeSpec_of\n  intros\n  \
         apply h_{e} <;> assumption\n\
         sim_read_quoted {port} {scan} parent h_{p} slot h_{d} cursor h_{s}_slot h_{s} \
         text h_{s}_text h_{s}_str at_ h_{s}_pos small h_{s}_small apart h_{s}_apart h_{d}_{s} \
         h_{d}_text heap h_{d}_heap h_{s}_heap h_{s}_text_heap statics h_statics {init} eat h_{eat} \
         view {view} escape esc mono h_{s}_room node {ns}.{rel} names {p} s_{s} b_{s} o_{s} \
         pos_{s}\n",
        c = escape.c,
        e = escape.name,
        eat = eat.name,
        view = view.c,
        ns = names.ns,
        rel = tree.rel(),
    ))
}

/// The tactic of the first template that takes a C side of the steps
/// `ops`, or why there is none.
pub(crate) fn tactic(ops: &[String], site: &Site<'_>) -> Result<String, String> {
    READERS
        .iter()
        .find(|t| t.ops.split_whitespace().eq(ops.iter()))
        .and_then(|t| (t.tactic)(site))
        .ok_or_else(|| {
            "a reader of a tagged tree's node with other steps than the templates of \
             `Equiv/SimRead.lean` take"
                .to_owned()
        })
}

#[cfg(test)]
#[path = "tree_read_tests.rs"]
mod tests;
