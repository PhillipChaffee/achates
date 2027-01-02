//! The modules of steps a theorem imports for the shape of its statement: a
//! `struct bstr` through a pointer (`Equiv/BstrRef.lean`), a cursor into a
//! C string (`Equiv/Cursor.lean`), a result that may be `(bstr){0}`
//! (`Equiv/NullBstr.lean`), a struct the C side allocates and returns
//! (`Equiv/AllocStruct.lean`), a talloc buffer the C side grows
//! (`Equiv/TaBuf.lean`, and its steps in `Equiv/TaGrow.lean`), a C string
//! given back (`Equiv/CStrBack.lean`), a ring buffer the C side may replace
//! (`Equiv/Rebuffer.lean`, and the steps of the talloc calls that replace
//! it in `Equiv/RingSteps.lean`), where a callee's view lies
//! (`Equiv/Views.lean`), a loop that moves a cursor
//! (`Equiv/CursorLoop.lean`), a pointer into a C string argument
//! (`Equiv/CStrViews.lean`), a loop that moves a `struct bstr` through a
//! pointer (`Equiv/SlotLoop.lean`), a run that stores under the fuel
//! bound, with the steps of its two functions (`Equiv/Measure.lean`:
//! `split_ext` and `bstr_split_tok`), a result that is NULL or related
//! against an `Option` (`Equiv/OrNull.lean`), where a callee leaves its
//! views for a caller that pops its locals (`Equiv/SlotView.lean`), and a
//! result that may be `(bstr){0}` there, or a callee given NULL for 16 bytes
//! it may write (`Equiv/NullView.lean`), a callee given a local of its
//! caller that holds `(bstr){0}` (`Equiv/LocalSlot.lean`), a loop that
//! grows a talloc buffer by calls (`Equiv/TaLoop.lean`), a frame that
//! also names a `struct bstr` written through a pointer
//! (`Equiv/Outs.lean`), a C string argument moved by an offset, or NULL,
//! against an `Option` of the offset (`Equiv/CStrMoved.lean`), a
//! struct a call opens on a backend (`Equiv/Open2.lean`, with the
//! bit-field stores of `Equiv/Bits.lean`), the frame of a call that may
//! open another inside (`Equiv/Dtor.lean`), C string arguments handed
//! to the outside world (`Equiv/CStrWorld.lean`), and a failed `assert`
//! (`Equiv/Assert.lean`, with the selection's module of the string
//! literals the `assert`s pass, which the generator writes), and a C
//! string built in a local from a view for `strtoll`, with a local for
//! its end (`Equiv/LocalCStr.lean`). Only the theorems of that
//! shape, or whose callees' scripts use the first three, `Views`,
//! `CStrViews`, `SlotLoop`, `Measure`, `SlotView`, `NullView`,
//! `LocalSlot`, `TaLoop`, `CStrMoved` or `LocalCStr`, or whose own script is one of the
//! loops, import them, and their text enters only those theorems' cache
//! keys.

use std::collections::BTreeSet;
use std::path::Path;

use anyhow::Result;

use super::{
    Scripted, Sides, cstr_world, cursor_loop, fill, in_range, inplace, passes, printf, regrow,
    sha256, shape, sims, slotloop, utf8,
};
use crate::equiv::lean::Def;
use crate::equiv::prove::Goal;
use crate::equiv::{
    arrays, asserts, blocks, byvalue, calleefn, calls, cstr_views, errno, inner, links, nullbstr,
    opened, rebuffer, ring, stated, strloop, taloop, views,
};

/// The module of the steps for a `struct bstr` through a pointer, and its
/// file.
const SLOT_MODULE: (&str, &str) = ("Equiv.BstrRef", "Equiv/BstrRef.lean");

/// The module of the steps for a struct the C side allocates and returns,
/// and its file.
const ALLOC_STRUCT_MODULE: (&str, &str) = ("Equiv.AllocStruct", "Equiv/AllocStruct.lean");

/// The module of the steps for a `struct bstr` whose talloc buffer the C
/// side may grow, and its file.
const TABUF_MODULE: (&str, &str) = ("Equiv.TaBuf", "Equiv/TaBuf.lean");

/// The module of the steps and the leaf of a talloc buffer that grows,
/// which the allocation tier tries first where it is imported, and its
/// file.
const TAGROW_MODULE: (&str, &str) = ("Equiv.TaGrow", "Equiv/TaGrow.lean");

/// The module of the steps for a C string the C side writes in place and
/// gives back, and its file.
const CSTR_BACK_MODULE: (&str, &str) = ("Equiv.CStrBack", "Equiv/CStrBack.lean");

/// The module of a result that is NULL, or something related, against
/// an `Option` (`Equiv.OrNull`), and its file.
pub(super) const OR_NULL_MODULE: (&str, &str) = ("Equiv.OrNull", "Equiv/OrNull.lean");

/// The module of a NULL-terminated array of C strings against the port's
/// vector of their bytes (`Equiv.StrList`), with the frame of a call that
/// only allocates and the contract of the world's lists of names, and its
/// file.
pub(super) const STR_LIST_MODULE: (&str, &str) = ("Equiv.StrList", "Equiv/StrList.lean");

/// The module of the world's memory a callee of the world returns a
/// pointer into (`Equiv.WorldBlock`) and of the contract of `getenv`,
/// which `Equiv/Open2.lean` imports, and its file.
pub(super) const ENV_MODULE: (&str, &str) = ("Equiv.Env", "Equiv/Env.lean");

/// The module of the contracts of `av_random_bytes` and of mpv's raw
/// clock, and its file.
const ENTROPY_MODULE: (&str, &str) = ("Equiv.Entropy", "Equiv/Entropy.lean");

/// The module of the struct tier's steps for a function with several
/// locals, some left undefined, and its file. The functions of the only
/// struct with an array of integers (`mp_rand_state`) have them.
const SEVERAL_MODULE: (&str, &str) = ("Equiv.Several", "Equiv/Several.lean");

/// The module of the clauses on the objects a callee leaves, and its file.
const KIN_VA_MODULE: (&str, &str) = ("Equiv.KinVa", "Equiv/KinVa.lean");

/// The modules a statement imports where it names a predicate of theirs,
/// in the order their text enters its sources.
const NAMED_MODULES: [(&str, (&str, &str)); 49] = [
    (shape::stolen::FRAME, shape::stolen::MODULE),
    ("Equiv.Entry ", sims::rows::MODULE),
    (shape::truthout::ESCAPE, sims::unescape::MODULE),
    // `errno`'s word, and the contracts of the callees that may set it,
    // which build on those of the world's other callees.
    (errno::RELATION, super::HOST_MODULE),
    (errno::RELATION, super::LOCALS_MODULE),
    (errno::RELATION, arrays::MODULE),
    (errno::RELATION, ENV_MODULE),
    (errno::RELATION, SEVERAL_MODULE),
    (errno::RELATION, ENTROPY_MODULE),
    (errno::RELATION, errno::MODULE),
    (errno::FILES, errno::FILES_MODULE),
    (errno::GROWN_WORLD, errno::GROWN_WORLD_MODULE),
    // The contract of the call that sets an entry of a dictionary.
    (
        "Equiv.Contract.avDictSet ",
        ("Equiv.AvDict", "Equiv/AvDict.lean"),
    ),
    // The walk over a dictionary, its end, and what opens a context.
    ("Equiv.Host.avioOpen2 ", links::OPEN_MODULE),
    // What frees it.
    ("Equiv.Host.avioClose ", crate::equiv::closing::CONTEXT),
    // A call of `write` with a whole buffer.
    (
        "Equiv.Host.write ",
        ("Equiv.HostWrite", "Equiv/HostWrite.lean"),
    ),
    ("Equiv.Contract.avDictGet ", links::OPEN_MODULE),
    ("Equiv.Contract.avDictFree ", links::OPEN_MODULE),
    // What the network's options are read and written with.
    ("Equiv.Host.configNetwork ", links::NET_MODULE),
    ("Equiv.Host.configAvopts ", links::NET_MODULE),
    ("Equiv.Host.userPath ", links::NET_MODULE),
    ("Equiv.Contract.snprintfLld ", links::NET_MODULE),
    // The contract of the sort of an array of pointers.
    (
        "Equiv.Contract.qsort ",
        ("CommonEquiv.Qsort", "common/CommonEquiv/Qsort.lean"),
    ),
    // The contract of the two calls that add text to a talloc string.
    (
        "Equiv.Contract.taAppend ",
        ("Equiv.AsprintfAppend", "Equiv/AsprintfAppend.lean"),
    ),
    // The contract of `ta_asprintf`, a binder of the theorems that take it,
    // with the steps for a string joined with it, which build on those of
    // a talloc buffer that grows.
    ("Equiv.Contract.taAsprintf ", TABUF_MODULE),
    ("Equiv.Contract.taAsprintf ", TAGROW_MODULE),
    (
        "Equiv.Contract.taAsprintf ",
        ("Equiv.Asprintf", "Equiv/Asprintf.lean"),
    ),
    // The contracts of `FFmpeg`'s hash functions, which say what bytes they
    // are handed as a pointer and its count do.
    ("Equiv.Contract.HashState", shape::sized::MODULE),
    (
        "Equiv.Contract.HashState",
        ("Equiv.Hash", "Equiv/Hash.lean"),
    ),
    ("Equiv.Contract.vsnprintfBlocks", KIN_VA_MODULE),
    ("Equiv.Contract.getcwdBlocks", KIN_VA_MODULE),
    (
        "dupAppendBuffer ",
        ("Equiv.TaAppend", "Equiv/TaAppend.lean"),
    ),
    // The contract of the one call of `mp_tprintf_buf`.
    (
        "Equiv.Contract.tprintfName ",
        ("Equiv.HexName", "Equiv/HexName.lean"),
    ),
    // Integers the C side only writes, through pointers that may be NULL.
    (shape::intout::SLOT, shape::intout::MODULE),
    (shape::viewpos::SLOT, shape::viewpos::MODULE),
    (shape::sized::PREDICATE, shape::sized::MODULE),
    (shape::columns::SLOTS, shape::columns::MODULE),
    // A view returned and the rest written, or `(bstr){0}` and no write.
    (shape::bstrref::SPLIT, shape::bstrref::SPLIT_MODULE),
    // An allocated `struct bstr` in a block of its own.
    (shape::results::FRESH, shape::results::FRESH_MODULE),
    // Room made in a talloc buffer the port does not take.
    (shape::taroom::SPACE, shape::taroom::MODULE),
    ("Equiv.MovedBy ", MOVED_MODULE),
    ("Equiv.StrList m ", STR_LIST_MODULE),
    (shape::strlist::NEW, STR_LIST_MODULE),
    ("Equiv.ParentsIn ", PARENTS_MODULE),
    // A printf-style count and the arguments apart from a buffer.
    ("Equiv.PrintfRes ", printf::MODULE),
    ("Equiv.ArgsApart ", printf::MODULE),
    // The clause of `vsnprintf`'s contract on the `va_list`s, a binder
    // of every theorem that assumes the contract (`links_clause.rs`).
    ("Equiv.Contract.vaKept ", printf::MODULE),
    (links::STRSTR, FILE_HOST_MODULE),
    (links::AV_GCD, ("Equiv.Gcd", "Equiv/Gcd.lean")),
];

/// The contracts with the world defined outside `Equiv/Host.lean`, each
/// with its module, which a theorem that takes it imports.
pub(super) const HOST_MODULES: [(&str, (&str, &str)); 11] = [
    (links::GETENV, ENV_MODULE),
    (links::RANDOM_BYTES, ENTROPY_MODULE),
    (links::RAW_TIME, ENTROPY_MODULE),
    (links::STR_LIST, STR_LIST_MODULE),
    (calleefn::AV_FREE, inner::MODULE),
    (links::CB_LOOKUP, OPEN_HOST_MODULE),
    (links::CANCEL_CHILD, OPEN_HOST_MODULE),
    (links::OPEN_PATH, FILE_HOST_MODULE),
    (links::CONFIG_MADE, MADE_HOST_MODULE),
    (links::REFERENCES_MADE, MADE_HOST_MODULE),
    (links::LOG_MADE, MADE_HOST_MODULE),
];

/// The module of the contracts of what an open asks of the world, and its
/// file.
const OPEN_HOST_MODULE: (&str, &str) = ("Equiv.OpenHost", "Equiv/OpenHost.lean");

/// The module of the contracts of the world's objects that end with a
/// stream, and its file.
const MADE_HOST_MODULE: (&str, &str) = ("Equiv.MadeHost", "Equiv/MadeHost.lean");

/// The module of the contracts of what the open of a file asks of the
/// system, and its file.
const FILE_HOST_MODULE: (&str, &str) = ("Equiv.FileHost", "Equiv/FileHost.lean");

/// The module of a C string argument moved by an offset, or NULL,
/// against an `Option` of the offset (`Equiv.CStrMoved`), and its file.
const MOVED_MODULE: (&str, &str) = ("Equiv.CStrMoved", "Equiv/CStrMoved.lean");

/// The module of the steps for a C string a function builds in a local
/// from a view and passes to `strtoll`, with a local `char *` for its end,
/// and its file.
pub(super) const LOCAL_CSTR_MODULE: (&str, &str) = ("Equiv.LocalCStr", "Equiv/LocalCStr.lean");

/// The contract of `strtoll`.
pub(super) const STRTOLL: &str = "Equiv.Contract.strtoll";

/// The module of the hypothesis that every live talloc allocation's
/// parent is a block of the memory (`Equiv.ParentsIn`), and its file.
const PARENTS_MODULE: (&str, &str) = ("Equiv.Parents", "Equiv/Parents.lean");

/// The definitions a statement's own text may name, each with its module:
/// the frame of a call that may open another stream, and a result that is
/// NULL or related.
const TEXT_MODULES: [(&str, (&str, &str)); 2] = [
    (inner::OPENED, inner::MODULE),
    ("Equiv.OrNull ", OR_NULL_MODULE),
];

/// The modules of this kind, which a caller imports where its callees'
/// scripts do.
pub(super) const SHAPE_MODULES: [&str; 39] = [
    SLOT_MODULE.0,
    blocks::MODULE.0,
    blocks::REST_MODULE.0,
    blocks::NULL_MODULE.0,
    blocks::LOCAL_MODULE.0,
    shape::cursor::MODULE.0,
    nullbstr::MODULE.0,
    views::MODULE.0,
    cstr_views::MODULE.0,
    slotloop::MODULE.0,
    views::MEASURE.0,
    taloop::MODULE.0,
    MOVED_MODULE.0,
    strloop::MODULE.0,
    LOCAL_CSTR_MODULE.0,
    sims::PATHS,
    sims::UTF8,
    sims::COPY,
    sims::FILL,
    sims::rows::MODULE.0,
    sims::escape::MODULE,
    sims::writer::STRING,
    sims::writer::TREE,
    sims::text::MODULE,
    sims::text::COPIES,
    sims::text::GROWN,
    sims::scan::MODULE,
    sims::percent::MODULE,
    sims::listed::MODULE,
    sims::null::MODULE,
    sims::known::MODULE,
    sims::columns::MODULE,
    sims::lists::WORLD,
    sims::lists::TABLES,
    sims::lists::SHOWN,
    sims::stolen::MODULE,
    sims::guess::MODULE,
    sims::unescape::MODULE.0,
    sims::parts::MODULE,
];

impl Sides {
    /// The modules the statement `st` needs, with the binders `binders`
    /// that the contracts of its callees add, imported, and their text, in
    /// the theorem's sources. For a cursor, the port's read of the string
    /// stays folded (out of `unfold`) for the step that relates it to the
    /// C side's.
    pub(super) fn add_shape_modules(
        &self,
        st: &shape::Statement,
        binders: &[String],
        unfold: &mut Vec<String>,
        imports: &mut BTreeSet<String>,
        sources: &mut String,
    ) {
        if st.bstr_slots() {
            self.add_module(SLOT_MODULE, imports, sources);
        }
        if st.cursor() {
            unfold.retain(|n| !n.ends_with(shape::cursor::CSTR_AT));
            self.add_module(shape::cursor::MODULE, imports, sources);
        }
        if nullbstr::admits_null(st) {
            self.add_module(nullbstr::MODULE, imports, sources);
        }
        if st.result_struct.is_some() {
            self.add_module(ALLOC_STRUCT_MODULE, imports, sources);
        }
        if st.ta_buffer() {
            self.add_module(TABUF_MODULE, imports, sources);
            self.add_module(TAGROW_MODULE, imports, sources);
        }
        if st.cstr_back() {
            self.add_module(CSTR_BACK_MODULE, imports, sources);
        }
        if rebuffer::rebuffers(st) {
            self.add_module(rebuffer::STEPS, imports, sources);
            self.add_module(rebuffer::MODULE, imports, sources);
        }
        if opened::opens(st) {
            unfold.extend(opened::unfold(st, &self.structs, &self.project.r_root));
            self.add_module(rebuffer::STEPS, imports, sources);
            self.add_module(ALLOC_STRUCT_MODULE, imports, sources);
            self.add_module(opened::BITS, imports, sources);
            self.add_module(ENV_MODULE, imports, sources);
            self.add_module(opened::MODULE, imports, sources);
        }
        for (_, module) in TEXT_MODULES.iter().filter(|(p, _)| st.text.contains(p)) {
            self.add_module(*module, imports, sources);
        }
        if cstr_world::applies(st) {
            cstr_world::adjust(unfold);
            self.add_module(cstr_world::MODULE, imports, sources);
        }
        let named = |p: &str| st.text.contains(p) || binders.iter().any(|b| b.contains(p));
        for (_, module) in NAMED_MODULES.iter().filter(|(p, _)| named(p)) {
            self.add_module(*module, imports, sources);
        }
        if shape::truthout::uses(&st.text) {
            self.add_module(TABUF_MODULE, imports, sources);
            self.add_module(shape::truthout::MODULE, imports, sources);
        }
        self.add_imported_modules(imports, sources);
        self.add_tree_args(st, imports, sources);
        if cstr_views::takes(&st.text) || imports.contains(cstr_views::MODULE.0) {
            self.add_module(views::MODULE, imports, sources);
            self.add_module(cstr_views::MODULE, imports, sources);
        }
    }

    /// The modules that the contracts a statement states as its callees'
    /// theorems name (`text`, with the contracts), where its own shape
    /// does not import them: the frame of an open (`Equiv.Opened`, of a
    /// backend's `open2` that `stream_slice.c`'s `open2` may reach), and
    /// the names of [`NAMED_MODULES`]. Imported, and their text in the
    /// theorem's sources.
    pub(super) fn add_contract_modules(
        &self,
        text: &str,
        imports: &mut BTreeSet<String>,
        sources: &mut String,
    ) {
        if text.contains("Equiv.Opened ") {
            self.add_module(opened::MODULE, imports, sources);
        }
        if text.contains(inner::OPENED) {
            self.add_module(inner::MODULE, imports, sources);
        }
        for (_, module) in NAMED_MODULES.iter().filter(|(p, _)| text.contains(p)) {
            self.add_module(*module, imports, sources);
        }
        self.add_closings(text, imports, sources);
    }

    /// The text of the modules of this kind that a script imports, its own
    /// or a callee's, in the theorem's sources, with the modules they
    /// build on.
    pub(super) fn add_imported_modules(
        &self,
        imports: &mut BTreeSet<String>,
        sources: &mut String,
    ) {
        if imports.contains(blocks::REST_MODULE.0) {
            self.add_module(blocks::REST_MODULE, imports, sources);
        }
        // `LocalSlot` builds on `NullView`, whose text enters the key with
        // its own.
        if imports.contains(blocks::LOCAL_MODULE.0) {
            imports.insert(blocks::NULL_MODULE.0.to_owned());
            self.add_module(blocks::LOCAL_MODULE, imports, sources);
        }
        // `NullView` builds on `SlotView` and `Measure`, whose text enters
        // the key with its own.
        if imports.contains(blocks::NULL_MODULE.0) {
            imports.insert(blocks::MODULE.0.to_owned());
            imports.insert(views::MEASURE.0.to_owned());
            self.add_module(blocks::NULL_MODULE, imports, sources);
        }
        // `Measure` builds on `Views` and `NullBstr`, whose text enters the
        // key with its own.
        if imports.contains(views::MEASURE.0) {
            imports.insert(views::MODULE.0.to_owned());
            self.add_module(nullbstr::MODULE, imports, sources);
            self.add_module(views::MEASURE, imports, sources);
        }
        // `LocalCStr` builds on `BstrRef`, whose text enters the key with
        // its own.
        if imports.contains(LOCAL_CSTR_MODULE.0) {
            self.add_module(SLOT_MODULE, imports, sources);
        }
        // A script that uses their steps, or a callee's that does, imports
        // them already: their text enters the key.
        // The slot loop's steps build on its facts, whose text enters the
        // key with theirs.
        self.add_with(views::MODULE, &[], imports, sources);
        self.add_with(slotloop::MODULE, &[slotloop::FACTS], imports, sources);
        for module in [
            blocks::MODULE,
            taloop::MODULE,
            MOVED_MODULE,
            strloop::MODULE,
            LOCAL_CSTR_MODULE,
            blocks::VIEW_BLOCK_MODULE,
        ] {
            if imports.contains(module.0) {
                self.add_module(module, imports, sources);
            }
        }
        self.add_with(cursor_loop::MODULE, &[], imports, sources);
        // The fill loop's tactics build on its lemmas, whose text enters
        // the key with theirs.
        self.add_with(fill::MODULE, &[fill::LEMMAS], imports, sources);
        self.add_with(inplace::MODULE, &[], imports, sources);
        self.add_with(passes::MODULE, &[], imports, sources);
        // The theorem of a shape that draws until a number is in range
        // builds on the loop rule and on the lemmas of checked
        // subtraction, whose text enters the key with its own.
        self.add_with(in_range::MODULE, &in_range::LEMMAS, imports, sources);
        // So does the theorem of a shape that asks with a larger and larger
        // buffer, on the loop rule for a passage of fuel and on the lemmas
        // of allocations, frames and strings.
        self.add_with(regrow::MODULE, &regrow::LEMMAS, imports, sources);
        // The UTF-8 template's tactic builds on the steps of a frame of
        // locals, whose text enters the key with its own.
        self.add_with(utf8::MODULE, &utf8::LEMMAS, imports, sources);
        // So do the printf template's theorems.
        self.add_with(printf::MODULE, &printf::LEMMAS, imports, sources);
        self.add_sim_modules(imports, sources);
    }

    /// The text of `module` in the theorem's sources where a script imports
    /// it, after the text of the modules it builds on (`lemmas`).
    fn add_with(
        &self,
        module: (&str, &str),
        lemmas: &[(&str, &str)],
        imports: &mut BTreeSet<String>,
        sources: &mut String,
    ) {
        if imports.contains(module.0) {
            for lemma in lemmas {
                self.add_module(*lemma, imports, sources);
            }
            self.add_module(module, imports, sources);
        }
    }

    /// Where the module of the relations `text` relates a ring buffer
    /// (`Equiv.RingField`): the predicate unfolded, and its module's text
    /// in the theorem's sources. Where it relates an array of pointers
    /// (`Equiv.PtrArray`), that module's text too.
    pub(super) fn add_ring(
        &self,
        text: &str,
        unfold: &mut Vec<String>,
        imports: &mut BTreeSet<String>,
        sources: &mut String,
    ) {
        if text.contains(ring::FIELD) {
            unfold.push(ring::FIELD.to_owned());
            self.add_module(ring::MODULE, imports, sources);
        }
        if text.contains(super::super::special::ARRAY) {
            self.add_module(super::super::special::MODULE, imports, sources);
        }
        // `ArrayMember` builds on the steps for locals and those on the
        // contracts with the world, whose text enters the key with its own.
        if arrays::named(text) {
            self.add_module(super::HOST_MODULE, imports, sources);
            self.add_module(super::LOCALS_MODULE, imports, sources);
            self.add_module(arrays::MODULE, imports, sources);
            self.add_module(SEVERAL_MODULE, imports, sources);
        }
        if byvalue::named(text) {
            self.add_module(byvalue::MODULE, imports, sources);
        }
    }

    /// The module `(module, file)`, imported, and its text, in the
    /// theorem's sources.
    pub(super) fn add_module(
        &self,
        (module, file): (&str, &str),
        imports: &mut BTreeSet<String>,
        sources: &mut String,
    ) {
        let text =
            crate::fsx::read_to_string(&self.project.lake_dir.join(file)).unwrap_or_default();
        imports.insert(module.to_owned());
        *sources = sha256::hex(format!("{sources}\n{text}").as_bytes());
    }

    /// `script`, a script of steps of `c_def`, with the runs and facts the
    /// view modules add ([`views::adjust`]), and what its callees'
    /// theorems (`summaries`) leave folded and import.
    pub(super) fn adjusted(
        &self,
        script: String,
        c_def: &Def,
        passed: &[(String, shape::Passed)],
        summaries: &[calls::Summary],
    ) -> Scripted {
        Scripted::of(
            views::adjust(script, c_def, passed, &self.c_defs),
            summaries,
        )
    }

    /// The strings module of the literals the selection's calls of
    /// `__assert_fail` pass, if they pass any: the module that imports its
    /// parts, and the parts by name ([`asserts::module_texts`]).
    fn strings_texts(&self) -> Option<(String, Vec<(String, String)>)> {
        let blocks = asserts::strings(&self.c_defs, &self.project.c_root);
        let lib = self.project.proved_lib();
        (!blocks.is_empty()).then(|| asserts::module_texts(&lib, &self.project.c_root, &blocks))
    }

    /// Writes the strings module and its parts (`Strings/Part<k>.lean`),
    /// and those of the literals that writers of trees append.
    pub(in crate::equiv) fn write_strings(&self) -> Result<()> {
        let literals = self.literals_texts().unwrap_or_default();
        write_parts(&self.project.literals_file(), literals)?;
        let strings = self.strings_texts().unwrap_or_default();
        write_parts(&self.project.strings_file(), strings)
    }

    /// Moves the contracts each goal states as its callees' theorems into
    /// definitions of a module of their own ([`stated`]), which the goal
    /// imports and unfolds first. Done on the final goals: a chain's steps
    /// restate a dispatcher's statement as written, and reuse its prelude.
    pub(in crate::equiv) fn state_contracts(&self, goals: &mut [Goal]) {
        for g in goals {
            let Some((text, defs, unfolds)) = stated::split(&g.name, &g.text) else {
                continue;
            };
            // The definitions' module imports what the theorem does.
            let module_text = format!(
                "{}/-! The contracts `{}` states as its callees' theorems, as the \
                 definitions its statement names. -/\n\n{defs}end {}\n",
                self.project.header(&g.imports),
                g.name,
                self.project.namespace()
            );
            g.sources = sha256::hex(format!("{}\n{module_text}", g.sources).as_bytes());
            g.imports.push(self.project.stated_module(&g.name));
            g.prelude = Some(match g.prelude.take() {
                Some(p) => format!("{unfolds}\n{p}"),
                None => unfolds,
            });
            g.text = text;
            self.stated_modules
                .borrow_mut()
                .insert(g.name.clone(), module_text);
        }
    }

    /// Writes the module of each theorem's stated contracts that a goal
    /// made (`Stated/<theorem>.lean`), and removes one that a run before
    /// wrote and that is not one now.
    pub(in crate::equiv) fn write_stated(&self) -> Result<()> {
        let dir = self.project.stated_dir();
        let modules = self.stated_modules.borrow();
        if dir.is_dir() {
            for entry in std::fs::read_dir(&dir)? {
                let path = entry?.path();
                let name = path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or_default();
                if !modules.contains_key(name) {
                    std::fs::remove_file(&path)?;
                }
            }
        }
        if modules.is_empty() {
            if dir.is_dir() {
                std::fs::remove_dir(&dir)?;
            }
            return Ok(());
        }
        std::fs::create_dir_all(&dir)?;
        for (thm, text) in modules.iter() {
            let path = dir.join(format!("{thm}.lean"));
            if crate::fsx::read_to_string(&path).ok().as_deref() != Some(text.as_str()) {
                std::fs::write(&path, text)?;
            }
        }
        Ok(())
    }

    /// The step for `__assert_fail` and the module of the literals it
    /// reads, imported, and their text, in the theorem's sources, when a
    /// definition the proof unfolds calls `__assert_fail`.
    pub(super) fn add_asserts(
        &self,
        unfold: &[String],
        imports: &mut BTreeSet<String>,
        sources: &mut String,
    ) {
        let fails = unfold
            .iter()
            .filter_map(|n| self.c_defs.get(n))
            .any(|d| asserts::calls(&d.body));
        let Some((main, parts)) = fails.then(|| self.strings_texts()).flatten() else {
            return;
        };
        self.add_module(asserts::MODULE, imports, sources);
        imports.insert(self.project.strings_module());
        for text in parts.iter().map(|(_, t)| t).chain([&main]) {
            *sources = sha256::hex(format!("{sources}\n{text}").as_bytes());
        }
    }
}

impl Scripted {
    /// `script`, which uses the theorems `summaries`: what they reach
    /// stays folded, and their modules are imported.
    pub(super) fn of(script: String, summaries: &[calls::Summary]) -> Self {
        let mut imports = views::imports(&script, summaries);
        blocks::imports(&script, &mut imports);
        Self {
            script,
            folded: summaries.iter().flat_map(|h| h.unfold.clone()).collect(),
            imports,
        }
    }
}

/// Writes the module `file` and its parts (`<module>/Part<k>.lean`), and
/// removes a part, or the module, that a run before wrote and that is not
/// one now.
fn write_parts(file: &Path, (main, parts): (String, Vec<(String, String)>)) -> Result<()> {
    let dir = file.with_extension("");
    if dir.is_dir() {
        for entry in std::fs::read_dir(&dir)? {
            let path = entry?.path();
            let name = path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or_default();
            if !parts.iter().any(|(n, _)| n == name) {
                std::fs::remove_file(&path)?;
            }
        }
    }
    if parts.is_empty() {
        if dir.is_dir() {
            std::fs::remove_dir(&dir)?;
        }
        if file.exists() {
            std::fs::remove_file(file)?;
        }
        return Ok(());
    }
    std::fs::create_dir_all(&dir)?;
    for (name, text) in &parts {
        std::fs::write(dir.join(format!("{name}.lean")), text)?;
    }
    std::fs::write(file, main)?;
    Ok(())
}

#[cfg(test)]
#[path = "written_tests.rs"]
mod tests;
