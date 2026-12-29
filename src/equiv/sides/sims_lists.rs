//! The step templates of a new list of names, a talloc array of C strings:
//! made from lists the world gives (`Equiv/SimLists.lean`), or from a
//! static table of backends, which another template searches for a name
//! (`Equiv/SimTables.lean`). A third logs the names of a list that a callee
//! makes (`Equiv/SimShown.lean`).

use std::fmt::Write as _;

use super::Site;
use crate::equiv::links;
use crate::equiv::shape::strlist;

/// The module of the templates that take the names of the world's lists.
pub(crate) const WORLD: &str = "Equiv.SimLists";

/// The module of the templates that walk a table of backends.
pub(crate) const TABLES: &str = "Equiv.SimTables";

/// The module of the template that logs the names of a list.
pub(crate) const SHOWN: &str = "Equiv.SimShown";

/// The operations of `MP_TARRAY_APPEND` up to the store.
macro_rules! room {
    () => {
        "loop once loop once let Talloc.ta_get_size UInt.div if≥ loop once \
         Talloc.ta_calc_prealloc_elems Talloc.ta_calc_array_size Talloc.ta_xrealloc_size \
         Talloc.ta_dbg_set_loc set break-if!= break-if!= Ptr.add "
    };
}

/// The operations of a call that appends a copy of a name.
macro_rules! append {
    ($name:literal) => {
        concat!(
            room!(),
            $name,
            "Talloc.ta_xstrdup Mem.store let SInt.add set break-if!= "
        )
    };
}

/// The operations of a call that ends the list with NULL.
macro_rules! end {
    () => {
        concat!(room!(), "let Mem.store let SInt.add set break-if!= ")
    };
}

/// The names of a row's list, which a function the row points to makes, or
/// which the row points to.
macro_rules! row {
    () => {
        "Ptr.add Mem.load let if!= Ptr.add Mem.load match | | | | set else set let let if!= set \
         else Ptr.add Mem.load set let let loop let if!= Ptr.add Mem.load set!= "
    };
}

/// Two lists of the world; for each name of the second the row of a table
/// that starts with it; two literals more.
pub(super) const KNOWN: &str = concat!(
    "let let Ext.mp_get_lavf_demuxers.call let Ext.mp_get_lavf_protocols.call let let loop \
     Ptr.add Mem.load break-if!= once let loop Ptr.add Mem.load break-if!= let once Ptr.add \
     Mem.load Ptr.add Mem.load Ptr.add Mem.load Libc.strcmp if!= break let loop Ptr.add Mem.load \
     Ptr.add Mem.load break-if!= once ",
    append!("Ptr.add Mem.load Ptr.add Mem.load "),
    "let SInt.add set set break break-if let SInt.add set let SInt.add set let loop Ptr.add \
     Mem.load break-if!= let once Ptr.add Mem.load Libc.strcmp if== ",
    append!(""),
    append!(""),
    "set break break-if let SInt.add set ",
    end!(),
    "Talloc.ta_free Talloc.ta_free return"
);

/// A list a callee makes and one of the world; the names of the second
/// that are not in the first and are none of two literals; two literals
/// more.
pub(super) const OTHER: &str = concat!(
    "let let call let Ext.mp_get_lavf_protocols.call let let loop Ptr.add Mem.load break-if!= \
     once let let loop Ptr.add Mem.load break-if!= let once Ptr.add Mem.load Ptr.add Mem.load \
     Libc.strcmp if== let set set break break-if let SInt.add set Ptr.add Mem.load Libc.strcmp \
     let if== Ptr.add Mem.load Libc.strcmp set== if break if ",
    append!("Ptr.add Mem.load "),
    "let SInt.add set ",
    append!(""),
    append!(""),
    end!(),
    "Talloc.ta_free Talloc.ta_free return"
);

/// The names of each row of a table, without the rows a flag leaves out.
pub(super) const COLLECT: &str = concat!(
    "let let let let loop UInt.div break-if< once Ptr.add Mem.load let let if!= Ptr.add Mem.load \
     SInt.shl set!= if break ",
    row!(),
    "break-if once Ptr.add Mem.load Mem.load if== break ",
    append!("Ptr.add Mem.load "),
    "let SInt.add set Talloc.ta_free let SInt.add set ",
    end!(),
    "return"
);

/// Whether a row of a table has a name.
pub(super) const FIND: &str = concat!(
    "let let loop UInt.div break-if< once Ptr.add Mem.load let let ",
    row!(),
    "break-if let once Ptr.add Mem.load Libc.strcmp if== let set set break break-if let SInt.add \
     set Talloc.ta_free if return let SInt.add set return"
);

/// A line logged, a list a callee makes, a line for each of its names, the
/// list freed, and a line with their number.
pub(super) const SHOW: &str = "let let Ext.mp_msg.call call let let loop Ptr.add Mem.load \
    break-if!= once Ptr.add Mem.load Ext.mp_msg.call let SInt.add set let SInt.add set \
    Talloc.ta_free Ext.mp_msg.call pure";

/// The theorems and contracts that give the lists `s` calls for.
fn calls(s: &Site<'_>) -> String {
    let callees = s.callees.iter().map(|h| format!("h_{}", h.name));
    let lists = s.host.iter().filter(|(_, of)| of == links::STR_LIST);
    let host = lists.map(|(h, _)| h.clone());
    callees.chain(host).collect::<Vec<_>>().join(", ")
}

/// The function that the definition `name` of the port names and whose
/// loop is `{function}{suffix}`, a definition of its own.
fn with_loop(s: &Site<'_>, name: &str, suffix: &str) -> Option<String> {
    let names = s.names(name);
    names
        .into_iter()
        .find(|n| s.r_defs.contains_key(&format!("{n}{suffix}")))
}

/// The port keeps the rows in a constant and has the search of a row in a
/// function of its own.
pub(super) fn known(s: &Site<'_>) -> Option<String> {
    let [rows] = &s.statics()[..] else {
        return None;
    };
    let port = s.rust;
    let (walk, again) = (format!("{port}_loop0"), format!("{port}_loop1"));
    s.r_defs.get(&again)?;
    let table = s.constant(port, "Result (alloc.vec.Vec (alloc.vec.Vec (")?;
    let add = with_loop(s, &walk, "_loop0")?;
    let search = format!("{add}_loop0");
    let copy = format!("{search}_loop0");
    s.r_defs.get(&copy)?;
    Some(format!(
        "sim_known_names calls [{}] table {table} static {rows} port {port} loop {walk} again \
         {again} add {add} rows {search} names {copy} compare {}",
        calls(s),
        s.named(&search, "strcmp")?
    ))
}

/// The port searches the list in a function of its own, and compares with
/// the two literals in another.
pub(super) fn other(s: &Site<'_>) -> Option<String> {
    let port = s.rust;
    let walk = format!("{port}_loop");
    let has = with_loop(s, &walk, "_loop")?;
    let search = format!("{has}_loop");
    let own = s
        .names(&walk)
        .into_iter()
        .find(|n| s.named(n, "strcmp").is_some())?;
    Some(format!(
        "sim_other_names calls [{}] port {port} loop {walk} has {has} search {search} own {own} \
         compare {}",
        calls(s),
        s.named(&search, "strcmp")?
    ))
}

/// What both walks over a table of backends are called with; `get` and
/// `list` are the offsets of the members, and `each` is the port's loop
/// over a row's names, in the function `add`.
fn walk(s: &Site<'_>, get: u32, list: u32, (add, each): (&str, &str)) -> Option<String> {
    let [table] = &s.statics()[..] else {
        return None;
    };
    let body = &s.c_def.body;
    let size = body.split_once("UInt.div (")?.1.split_once(' ')?.0;
    let size: u32 = size.parse().ok()?;
    let port = s.rust;
    let r_loop = format!("{port}_loop");
    let info = s.named(add, "info_protocols")?;
    let run = s.named(&info, "call_get_protocols")?;
    let clone = with_loop(s, &info, "_loop")?;
    Some(format!(
        "calls [{}] static {table} size {} at {get} {list} kinds {} infos {} row {} port {port} \
         loop {r_loop} add {add} each {each} info {info} has {} run {run} clone {clone} copy \
         {clone}_loop",
        calls(s),
        size / 8,
        kinds(s, &run)?,
        s.constant(port, "Result (alloc.vec.Vec ")?,
        s.named(&r_loop, "stream_info")?,
        s.named(&info, "has_get_protocols")?,
    ))
}

/// The relation of the C side's pointer to a function to the port's name
/// for it, NULL first: `run`, the port's match on the name, calls the
/// function whose theorem is about the C function at the pointer.
fn kinds(s: &Site<'_>, run: &str) -> Option<String> {
    let body = &s.r_defs.get(run)?.body;
    let mut arms: Vec<(String, &str)> = Vec::new();
    for arm in body.split("\n  | ").skip(1) {
        let (name, does) = arm.split_once("=>")?;
        arms.push((format!("{}.{}", s.root(), name.trim()), does));
    }
    let named = |of: &dyn Fn(&str) -> bool| {
        let mut found = arms.iter().filter(|(_, does)| of(does));
        match (found.next(), found.next()) {
            (Some((name, _)), None) => Some(name),
            _ => None,
        }
    };
    let null = named(&|does| does.trim() == "fail panic")?;
    let mut out = format!("(fun f g => (g = {null} ∧ f = Achates.Ptr.null)");
    for c in strlist::through(s.c_def) {
        let rust = &s.callees.iter().find(|h| h.is_of(&c))?.rust;
        let short = rust.strip_prefix(&format!("{}.", s.root()))?;
        let kind = named(&|does| does.split_whitespace().any(|w| w == short))?;
        let (_, name) = c.split_once('.')?;
        let _ = write!(out, " ∨ (g = {kind} ∧ f = Achates.Ptr.fn \"{name}\")");
    }
    Some(out + ")")
}

/// The offsets of the members of a row that the C side reads, each once,
/// in order (`Ptr.add stream_info_4 1 44`).
fn offsets(s: &Site<'_>) -> Vec<u32> {
    let mut out = Vec::new();
    for l in s.c_def.body.lines() {
        let Some((_, member)) = l.split_once(" ← Ptr.add ") else {
            continue;
        };
        let k = match member.split_whitespace().collect::<Vec<_>>()[..] {
            [_, "1", k] => k.parse().ok(),
            _ => None,
        };
        out.extend(k.filter(|k| !out.contains(k)));
    }
    out
}

/// The names of the rows, collected: the port takes a row's in a function
/// of its own.
pub(super) fn collect(s: &Site<'_>) -> Option<String> {
    let [origin, get, list] = offsets(s)[..] else {
        return None;
    };
    let only = s.param(0)?;
    let r_loop = format!("{}_loop", s.rust);
    let add = with_loop(s, &r_loop, "_loop")?;
    let each = format!("{add}_loop");
    let flag = s.constant(&r_loop, "Result Std.I32")?;
    let shifted = s.c_def.body.split_once("SInt.shl (")?.1;
    let numbers: Vec<u32> = shifted
        .lines()
        .next()?
        .split(|c: char| !c.is_ascii_digit())
        .filter_map(|n| n.parse().ok())
        .collect();
    // `(4 : I32) (SInt.toInt (2 : I32))`: the widths are numbers, too.
    let [n, 32, by, 32] = numbers[..] else {
        return None;
    };
    let bit = n.checked_shl(by)?;
    Some(format!(
        "sim_table_names {} byte {} origin {origin} unless {only} flag {flag} bit {bit} {bit}#i32",
        walk(s, get, list, (&add, &each))?,
        s.named(&each, "cstr_at")?
    ))
}

/// Whether a row has the name of the C string argument.
pub(super) fn find(s: &Site<'_>) -> Option<String> {
    let [get, list] = offsets(s)[..] else {
        return None;
    };
    let p = s.param(0)?;
    let r_loop = format!("{}_loop", s.rust);
    let add = with_loop(s, &r_loop, "_loop")?;
    let each = format!("{add}_loop");
    Some(format!(
        "sim_table_find {} compare {} text s_{p} given h_{p}",
        walk(s, get, list, (&add, &each))?,
        s.named(&each, "strcmp")?
    ))
}

/// The names of a list logged: the port walks it in a function of its own.
pub(super) fn show(s: &Site<'_>) -> Option<String> {
    let [_, _, _] = s.texts else {
        return None;
    };
    let walk = with_loop(s, s.rust, "_loop")?;
    let (log, _) = s.host.iter().find(|(_, of)| of == "Equiv.Host.mpMsg")?;
    Some(format!(
        "{}sim_shown_names calls [{}] log {log} texts {} port {} walk {walk} loop {walk}_loop",
        s.text_facts(),
        s.callee(0)?,
        s.text_names(),
        s.rust
    ))
}
