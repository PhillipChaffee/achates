//! A pointer to an entry of a static array of C structs, where the port
//! takes the entry's index. `bsearch` hands its comparison function one:
//! `misc/language.c`'s `lang_compare(const void *key, const void *lang)`
//! gets a pointer into `langmap`, and the port's an index into `LANGMAP`.
//!
//! The port keeps the C array as an array of its own struct
//! ([`RowTable`]). Its fields, in order, are the bytes of the C struct: a
//! guess from the sizes, which the fact of the two arrays
//! (`Equiv.IsRows`, `Equiv/SimRows.lean`) proves entry by entry.

use super::{Arg, Param, StructArgs};
use crate::equiv::lean::Def;
use crate::equiv::structs::{self, Record};

/// A static array of C structs and the port's array for it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RowTable {
    /// The C array's Lean name (`Misc.Statics.g_Misc_Language_c_langmap`).
    pub(crate) c: String,
    /// The number of its structs, and the bytes of one.
    pub(crate) len: u64,
    pub(crate) size: u64,
    /// The port's array (`rmpv_misc.language.tables.LANGMAP`).
    pub(crate) rust: String,
    /// The port's struct (`rmpv_misc.language.Lang`).
    ty: String,
    /// Its fields, in order.
    fields: Vec<Field>,
}

/// A field of the port's struct: a byte, or an array of bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Field {
    name: String,
    /// Where its bytes start in the C struct.
    byte: u64,
    /// It is an array.
    array: bool,
}

/// A string an entry holds: an array of bytes and a byte with its length.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Text<'a> {
    array: &'a Field,
    len: &'a Field,
}

/// The tag of the structs of a C array of them, and their number
/// (`array<const struct lang; 206>`).
pub(crate) fn array_of_structs(ty: &str) -> Option<(&str, u64)> {
    let (elem, len) = ty
        .strip_prefix("array<")?
        .strip_suffix('>')?
        .split_once("; ")?;
    let elem = elem.strip_prefix("const ").unwrap_or(elem);
    let tag = elem.strip_prefix("struct ")?;
    let named = !tag.contains(['<', ' ', '(']);
    named.then_some((tag, len.parse().ok()?))
}

/// The bytes the port's type `ty` takes in the C struct, and whether it is
/// an array of them; none for a type that is neither.
fn bytes(ty: &str) -> Option<(u64, bool)> {
    if ty == "Std.U8" {
        return Some((1, false));
    }
    let len = ty.strip_prefix("Array Std.U8 ")?.strip_suffix("#usize")?;
    Some((len.parse().ok()?, true))
}

impl RowTable {
    /// The C array `c` of `len` structs `record`, and the port's array
    /// `rust` of the Aeneas file `text`, under the root namespace `root`;
    /// or why they are not one for one.
    pub(crate) fn of(
        c: &str,
        (record, len): (&Record, u64),
        rust: &Def,
        (root, text): (&str, &str),
    ) -> Result<Self, String> {
        let name = &rust.name;
        let (ty, count) = rust
            .ret
            .trim()
            .strip_prefix("Array ")
            .and_then(|r| r.rsplit_once(' '))
            .ok_or_else(|| format!("`{name}` is no array"))?;
        if count != format!("{len}#usize") {
            return Err(format!("`{name}` has {count} entries, `{c}` {len}"));
        }
        let named =
            structs::fields(text, ty).ok_or_else(|| format!("no fields of `{ty}` ({name})"))?;
        let (mut fields, mut byte) = (Vec::new(), 0);
        for (field, ft) in named {
            let (size, array) =
                bytes(&ft).ok_or_else(|| format!("`{ty}.{field}` is `{ft}`, not bytes"))?;
            fields.push(Field {
                name: field,
                byte,
                array,
            });
            byte += size;
        }
        if byte != record.size {
            return Err(format!(
                "`{ty}` has {byte} bytes, and `struct {}` {}",
                record.tag, record.size
            ));
        }
        Ok(Self {
            c: c.to_owned(),
            len,
            size: record.size,
            rust: name.clone(),
            ty: format!("{root}.{ty}"),
            fields,
        })
    }

    /// The bytes of an entry, as a function of the port's struct.
    fn row(&self) -> String {
        let fields: Vec<String> = self
            .fields
            .iter()
            .map(|f| {
                let n = &f.name;
                if f.array {
                    format!("a.{n}.val")
                } else {
                    format!("[a.{n}]")
                }
            })
            .collect();
        format!("(fun (a : {}) => {})", self.ty, fields.join(" ++ "))
    }

    /// The fact of the two arrays as `h_rows`, for every memory that holds
    /// the static objects `init` leaves, so that it becomes a theorem of
    /// its own (`prove::hoist`), and then for the theorem's.
    pub(crate) fn have(&self, init: &str) -> String {
        format!(
            "have h_rows (m : Achates.Mem) (h_statics : Equiv.StaticsReady {init} m) : \
             Equiv.IsRows m {} {} {} {} {}.val := by\n  static_rows h_statics\n\
             specialize h_rows m h_statics\n",
            self.c,
            self.size,
            self.len,
            self.row(),
            self.rust
        )
    }

    /// The string of an entry that the port's `body` reads: the one array
    /// and the one byte it names of the variable it binds to an entry.
    pub(crate) fn text_of<'a>(&'a self, body: &str) -> Option<Text<'a>> {
        let short = self.rust.split_once('.').map_or("", |(_, s)| s);
        let var = body.lines().find_map(|l| {
            let (var, value) = l.trim().strip_prefix("let ")?.split_once(" ← ")?;
            value
                .strip_prefix("Array.index_usize ")?
                .strip_prefix(short)?
                .starts_with(' ')
                .then_some(var)
        })?;
        let words: Vec<&str> = body
            .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
            .collect();
        let one = |array: bool| {
            let mut read = self.fields.iter().filter(|f| {
                f.array == array && words.contains(&format!("{var}.{}", f.name).as_str())
            });
            read.next().filter(|_| read.next().is_none())
        };
        Some(Text {
            array: one(true)?,
            len: one(false)?,
        })
    }

    /// Where the string `t` is in every entry, as `h_text`.
    pub(crate) fn have_text(&self, t: Text<'_>) -> String {
        format!(
            "have h_text : ∀ a ∈ {}.val, Equiv.RowStr ({} a) {} {} a.{}.val a.{} := by\n  \
             decide +kernel\n",
            self.rust,
            self.row(),
            t.array.byte,
            t.len.byte,
            t.array.name,
            t.len.name
        )
    }

    /// What a search of the array for `key` returns, up to its pointer and
    /// the string `t` the port returns (`Equiv.Found`).
    pub(crate) fn found(&self, t: Text<'_>, key: &str) -> String {
        format!(
            "(Equiv.Found {} {} {} {}.val (fun a => a.{}.val) (fun a => a.{}) {key})",
            self.c, self.size, self.len, self.rust, t.array.name, t.len.name
        )
    }
}

/// The kind of the C parameter `ir` (Lean type `c_lean`) that the port
/// takes as `rust`, if it points to a struct of a static array the port
/// has, and the port takes an index.
pub(super) fn arg<'a>(
    c_lean: &str,
    ir: &str,
    rust: &str,
    structs: &'a StructArgs,
) -> Option<Arg<'a>> {
    if c_lean != "Ptr" || rust != "Std.Usize" {
        return None;
    }
    structs
        .tables
        .get(structs::pointee_tag(ir)?)
        .map(Arg::Entry)
}

/// The parameter's binders, its Rust argument, its kind in words, and its
/// hypothesis in words.
pub(super) fn param_text(
    p: &Param<'_>,
    t: &RowTable,
) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    let array = t.c.rsplit('.').next().unwrap_or(&t.c);
    (
        format!(
            "({n} : Achates.Ptr) (i_{n} : Aeneas.Std.Usize) \
             (h_{n} : Equiv.Entry {} {} {} {n} i_{n})",
            t.c, t.size, t.len
        ),
        format!("i_{n}"),
        "table entry",
        Some(format!(
            "`{n}` (`{ir}`) points to entry `i_{n}` of the static array `{array}`, \
             {} structs of {} bytes",
            t.len, t.size
        )),
    )
}

#[cfg(test)]
#[path = "entry_tests.rs"]
mod tests;
