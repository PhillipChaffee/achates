//! The static objects a C function reads, each paired with the port's
//! counterpart of the same name, and the fact `Equiv/Global.lean` states
//! for the pair. The fact is chosen by both sides' types: the C object's
//! as the front end types it, and the Rust definition's as Aeneas wrote
//! it. Nothing is written by hand for a table: a pair whose types no fact
//! relates gets none, and the reason.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use super::{Record, Scripted, Sides};
use crate::equiv::lean::Def;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::entry::{RowTable, array_of_structs};
use crate::equiv::{calls, shape, tabloop};
use crate::ir::TranslationUnit;
use crate::types::{QualType, Type};

/// The module of the facts and of the steps that read them, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Global", "Equiv/Global.lean");

/// A C object with static storage, as the front end types it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum CObject {
    /// An array of that many `char`s, of any signedness.
    Chars(u64),
    /// An array of that many pointers to `char`.
    Strings(u64),
    /// An array of that many integers of the width, signed or not.
    Ints { len: u64, bits: u32, signed: bool },
    /// Any other type, as the front end prints it.
    Other(String),
}

impl CObject {
    /// The kind of an object of type `ty`.
    pub(crate) fn of(ty: &QualType) -> Self {
        let char_like = |t: &QualType| matches!(&t.ty, Type::Int(i) if i.bits == 8);
        match &ty.ty {
            Type::Array {
                elem,
                len: Some(len),
            } => match &elem.ty {
                Type::Int(_) if char_like(elem) => Self::Chars(*len),
                Type::Int(i) => Self::Ints {
                    len: *len,
                    bits: i.bits,
                    signed: i.signed,
                },
                Type::Pointer(p) if char_like(p) => Self::Strings(*len),
                _ => Self::Other(ty.to_string()),
            },
            _ => Self::Other(ty.to_string()),
        }
    }
}

/// The file-scope objects of a translation unit, by the suffixes their
/// Lean names end with: `<Stem>_c_<name>` for an object of the file
/// (`g_Misc_Charset_conv_c_utf_bom`), and `<name>` alone, the whole name
/// after `g_`, for one with external linkage.
pub(crate) fn of_unit(file: &str, tu: &TranslationUnit) -> BTreeMap<String, CObject> {
    let base = file.rsplit('/').next().unwrap_or(file);
    let stem = base.strip_suffix(".c").unwrap_or(base);
    let mut chars = stem.chars();
    let upper: String = chars
        .next()
        .map(|c| c.to_ascii_uppercase())
        .into_iter()
        .chain(chars)
        .collect();
    tu.globals
        .values()
        .filter(|g| g.in_main_file)
        .flat_map(|g| {
            let kind = CObject::of(&g.ty);
            [
                (format!("{upper}_c_{}", g.name), kind.clone()),
                (format!("={}", g.name), kind),
            ]
        })
        .collect()
}

/// A static object a C function reads, paired with the port's counterpart.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Global {
    /// The C object's Lean name (`Misc.Statics.g_..`).
    pub(crate) c: String,
    /// The port's counterpart: a constant, or a function of an index.
    pub(crate) rust: String,
    /// The fact of the pair, in the memory `m`.
    pub(crate) fact: String,
    /// What the C object is.
    pub(crate) kind: CObject,
}

impl Global {
    /// The `have` a script states the fact with, named after the C
    /// object's last part: for every memory that holds the static
    /// objects, so that the proof becomes a theorem of its own
    /// (`prove::hoist`), and then for the theorem's.
    pub(crate) fn have(&self) -> String {
        let (statics, short) = self.c.rsplit_once('.').unwrap_or(("", &self.c));
        format!(
            "have h_{short} (m : Achates.Mem) (h_statics : Equiv.StaticsReady {statics}.init m) : \
             {} := by\n  static_global h_statics\nspecialize h_{short} m h_statics\n",
            self.fact
        )
    }
}

/// The last part of a dotted name, and how it compares ([`norm`]).
fn last(d: &Def) -> String {
    norm(d.name.rsplit('.').next().unwrap_or(&d.name))
}

/// A name without case and underscores, for comparing a C name with a
/// Rust one (`mp_path_separators`, `MP_PATH_SEPARATORS`).
fn norm(name: &str) -> String {
    name.chars()
        .filter(|c| *c != '_')
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

/// The fact of the C object `c`, of kind `kind`, and the Rust definition
/// `r`, if their types pair; or why they do not.
pub(crate) fn fact(c: &str, kind: &CObject, r: &Def) -> Result<String, String> {
    let rt = r.ret.trim();
    let one_index = r.params.len() == 1 && r.params.first().is_some_and(|(_, t)| t == "Std.Usize");
    let name = &r.name;
    match kind {
        CObject::Strings(n) if one_index && rt == "Result (Slice Std.U8)" => {
            Ok(format!("Equiv.StrTable m {c} {n} {name}"))
        }
        CObject::Chars(_) if r.params.is_empty() && rt == "Slice Std.U8" => {
            Ok(format!("Equiv.IsCStr m {c} {name}"))
        }
        CObject::Chars(_) if r.params.is_empty() && rt.starts_with("Array Std.U8 ") => Ok(format!(
            "Equiv.IsCStr m {c} (Aeneas.Std.Array.to_slice {name})"
        )),
        CObject::Ints { len, bits, signed }
            if r.params.is_empty()
                && rt
                    == format!(
                        "Array Std.{}{bits} {len}#usize",
                        if *signed { 'I' } else { 'U' }
                    ) =>
        {
            Ok(format!("Equiv.IsTable m {c} {name}"))
        }
        _ => Err(format!(
            "the static object `{c}` ({kind:?}) and `{name}` (`{rt}`) have no fact"
        )),
    }
}

impl Sides {
    /// The C name and the type of the static object of the Lean name `c`
    /// (`Misc.Statics.g_Misc_Language_c_langmap`).
    fn object(&self, c: &str) -> Option<(&str, &CObject)> {
        let short = c.rsplit('.').next().unwrap_or(c);
        let tail = short.strip_prefix("g_").unwrap_or(short);
        let (key, kind) = self
            .c_objects
            .iter()
            .filter(|(k, _)| {
                k.strip_prefix('=').map_or_else(
                    || tail.ends_with(&format!("_{k}")) || tail == k.as_str(),
                    |v| tail == v,
                )
            })
            .max_by_key(|(k, _)| k.len())?;
        let var = key
            .strip_prefix('=')
            .unwrap_or_else(|| key.split_once("_c_").map_or(key.as_str(), |(_, v)| v));
        Some((var, kind))
    }

    /// The static arrays of the C structs `records` that the port keeps as
    /// arrays of its own structs (of the Aeneas file `text`), by the tag of
    /// the struct. A struct with two such arrays has none: a pointer to it
    /// does not say which one it points into.
    pub(super) fn row_tables(
        &self,
        records: &BTreeMap<String, Record>,
        text: &str,
    ) -> BTreeMap<String, RowTable> {
        let mut found: BTreeMap<String, Vec<RowTable>> = BTreeMap::new();
        for c in self.c_defs.keys().filter(|n| n.contains(".Statics.g_")) {
            let Some((var, CObject::Other(ty))) = self.object(c) else {
                continue;
            };
            let Some((tag, len)) = array_of_structs(ty) else {
                continue;
            };
            let Some(record) = records.get(tag) else {
                continue;
            };
            let port = (self.project.r_root.as_str(), text);
            let made = self
                .r_defs
                .values()
                .filter(|d| d.params.is_empty() && last(d) == norm(var))
                .filter_map(|r| RowTable::of(c, (record, len), r, port).ok());
            found.entry(tag.to_owned()).or_default().extend(made);
        }
        found
            .into_iter()
            .filter_map(|(tag, tables)| {
                let [table] = <[RowTable; 1]>::try_from(tables).ok()?;
                Some((tag, table))
            })
            .collect()
    }

    /// The static objects `c_def` names itself (`Statics.g_..`), each with
    /// its counterpart among the definitions of `rust`'s module and those
    /// under it (`language.tables`), by name without case and underscores,
    /// and the fact of the pair; or why one has none.
    pub(super) fn globals(&self, c_def: &Def, rust: &str) -> Result<Vec<Global>, String> {
        let module = rust.rsplit_once('.').map_or("", |(m, _)| m);
        let mut out = Vec::new();
        for c in self.c_defs.keys().filter(|n| n.contains(".Statics.g_")) {
            let short = c.rsplit('.').next().unwrap_or(c);
            if !c_def.body.contains(&format!("Statics.{short}")) {
                continue;
            }
            let Some((var, kind)) = self.object(c) else {
                return Err(format!("the static object `{c}` has no C type"));
            };
            let Some(r) = self
                .r_defs
                .values()
                .filter(|d| d.name.starts_with(&format!("{module}.")))
                .find(|d| last(d) == norm(var))
            else {
                return Err(format!(
                    "the static object `{c}` has no counterpart in `{module}`"
                ));
            };
            out.push(Global {
                c: c.clone(),
                rust: r.name.clone(),
                fact: fact(c, kind, r)?,
                kind: kind.clone(),
            });
        }
        Ok(out)
    }

    /// The script of a loop that reads static objects: a scan below a
    /// search's result ([`calls::scan`]) or a loop over tables of strings
    /// ([`Sides::table_loop`]); or none, with why after `why` in `reach`.
    pub(super) fn statics_loop(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, shape::Passed)],
        summaries: &[calls::Summary],
        why: &str,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        let scan = calls::scan(c_def, rust, passed, summaries, &self.c_defs, &self.r_defs);
        let found = match scan {
            Ok((s, object)) => {
                let mut s = Scripted::of(s, summaries);
                s.folded.insert(object);
                Ok(s)
            }
            Err(scan) => self
                .table_loop(c_def, rust, passed, summaries)
                .map_err(|table| {
                    format!("{why}; below a search's result: {scan}; over tables: {table}")
                }),
        };
        match found {
            Ok(s) => {
                reach.c_loop = CLoop::Template;
                Some(s)
            }
            Err(why) => {
                reach.c_loop = CLoop::NoTemplate(why);
                None
            }
        }
    }

    /// The script of a loop over static tables of strings
    /// ([`tabloop::script`]): it imports the facts' module and keeps the
    /// port's counterparts folded, for the steps that read them; or why
    /// the template does not take `c_def`.
    pub(super) fn table_loop(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, shape::Passed)],
        summaries: &[calls::Summary],
    ) -> Result<Scripted, String> {
        let globals = self.globals(c_def, rust)?;
        let script = tabloop::script(
            c_def,
            rust,
            passed,
            summaries,
            &globals,
            &self.c_defs,
            &self.r_defs,
        )?;
        let mut s = Scripted::of(script, summaries);
        s.folded.extend(globals.iter().map(|g| g.rust.clone()));
        s.imports.insert(MODULE.0.to_owned());
        Ok(s)
    }

    /// The facts' module's text, in the sources of a theorem that
    /// imports it.
    pub(super) fn add_global_module(&self, imports: &mut BTreeSet<String>, sources: &mut String) {
        if imports.contains(MODULE.0) {
            self.add_module(MODULE, imports, sources);
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;
    use crate::equiv::lean;

    fn def(text: &str) -> Def {
        lean::parse(text)
            .into_iter()
            .next()
            .expect("one definition")
    }

    #[test]
    fn a_table_of_strings_and_a_function_of_the_index_pair() {
        let r =
            def("def charset_conv.utf_bom (n : Std.Usize) : Result (Slice Std.U8) := do\n  ok s\n");
        assert_eq!(
            fact("Misc.Statics.g_utf_bom", &CObject::Strings(3), &r).as_deref(),
            Ok("Equiv.StrTable m Misc.Statics.g_utf_bom 3 charset_conv.utf_bom")
        );
    }

    #[test]
    fn a_char_array_and_a_byte_slice_constant_pair() {
        let r = def(
            "def path_utils.SEPS : Slice Std.U8 := Array.to_slice (Array.make 1#usize [47#u8])\n",
        );
        assert_eq!(
            fact("g", &CObject::Chars(2), &r).as_deref(),
            Ok("Equiv.IsCStr m g path_utils.SEPS")
        );
        let a = def("def path_utils.SEPS : Array Std.U8 1#usize := Array.make 1#usize [47#u8]\n");
        assert_eq!(
            fact("g", &CObject::Chars(2), &a).as_deref(),
            Ok("Equiv.IsCStr m g (Aeneas.Std.Array.to_slice path_utils.SEPS)")
        );
    }

    #[test]
    fn an_integer_table_pairs_with_an_array_of_its_width_only() {
        let r = def(
            "def t.TAB : Array Std.U16 4#usize := Array.make 4#usize [1#u16, 2#u16, 3#u16, 4#u16]\n",
        );
        let k = CObject::Ints {
            len: 4,
            bits: 16,
            signed: false,
        };
        assert_eq!(fact("g", &k, &r).as_deref(), Ok("Equiv.IsTable m g t.TAB"));
        let wide = CObject::Ints {
            len: 4,
            bits: 32,
            signed: false,
        };
        assert!(fact("g", &wide, &r).is_err());
    }

    #[test]
    fn other_pairs_get_a_reason() {
        let r = def("def t.f (n : Std.Usize) : Result Std.U8 := do\n  ok 0#u8\n");
        let why = fact("g", &CObject::Strings(3), &r).unwrap_err();
        assert!(why.contains("have no fact"), "{why}");
    }
}
